"""Recreate the finite tables using only Python 3.10+. Lean checks the evidence."""
from itertools import combinations, product
from pathlib import Path
import sys


def generate():
    neighbors = [set() for _ in range(37)]

    def edge(x,y):
        if x == y or y in neighbors[x]:
            raise ValueError((x,y))
        neighbors[x].add(y)
        neighbors[y].add(x)

    def join(xs,ys):
        for a,b in product(xs,ys):
            edge(a,b)

    def clique(vs):
        for a,b in combinations(vs,2):
            edge(a,b)

    clique(range(6))
    join([6],range(2,6))
    clique([6,7,8])
    join([7,8],[9,10])
    arm_cuts=[]
    arms=[]
    chosen={2,6,7,8}
    for j,g in enumerate([11,24]):
        arm=set(range(g,g+13))
        arms.append(arm)
        p,q=g+2,g+3
        u,v,w=[list(range(g+a,g+a+3)) for a in (4,7,10)]
        for group in ([g,g+1],[p,q],u,v,w):
            clique(group)
        join([g,g+1],[7+j,9,10,p,q])
        join([p],u)
        join([q],v)
        for i in range(3):
            edge(u[i],v[i])
            for h in range(3):
                if i!=h:
                    join([w[i]],[u[h],v[h]])
        # The first boundary forces a gate. The other twelve need four more hits.
        arm_cuts.append([arm-{g,g+1},set(u+v+w),set(u+w),set(v+w)]+[{x} for x in w+u+v])
        chosen.update([g,p,q,u[0],u[1]])
    H=set(range(6,37))
    center_cuts=[H,H-{6},H-{6,7,8},*arms]

    def form(vs):
        return '['+','.join(str(i) for i in sorted(vs))+']'

    def table(cuts,zone):
        entries=[]
        for xs in cuts:
            nb=set.union(*(neighbors[x] for x in xs))-xs
            if not nb or not nb<=set(zone):
                raise ValueError((xs,nb))
            entries.append('('+form(xs)+', '+form(nb)+')')
        return '[\n    '+',\n    '.join(entries)+']'

    graph=',\n    '.join(form(xs) for xs in neighbors)
    source=f'''import Cert

/-!
One 37-vertex block of the six-regular family.
0,1 are the two portals. 2..5 are s1..s4, 6 is x, 7,8 are z1,z2, and
9,10 are c1,c2. Each of the arms (11..23 and 24..36) is ordered as
g1,g2,p,q,U1,U2,U3,V1,V2,V3,W1,W2,W3.
All finite certificates below are reduced by the Lean kernel.
-/
namespace Linial
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rowsSix : List (List Nat) := [
    {graph}]

def blockSix : Block where
  m := 37
  u := 0
  v := 1
  diff := by decide
  edge := fun x y => (rowsSix[x.val]?.getD []).contains y.val

namespace FamilySix

theorem sym : ∀ x y : Fin 37, blockSix.edge x y = true → blockSix.edge y x = true := by
  decide +kernel

theorem irr : ∀ x : Fin 37, blockSix.edge x x = false := by decide +kernel

theorem degrees : ∀ x : Fin 37, localDeg blockSix x = 6 := by
  decide +kernel
'''
    for label,zone,ws,minimum in [('center',range(2,11),center_cuts,4),
                                  ('left',arms[0],arm_cuts[0],5),
                                  ('right',arms[1],arm_cuts[1],5)]:
        source+=f'''
def {label} : Zone blockSix := {form(zone)}
def {label}Cuts : Table blockSix := {table(ws,zone)}

theorem {label}Cost (C : Fin 37 → Bool) (h : Here blockSix C) :
    {minimum} ≤ cnt {label} C :=
  cost blockSix C h {label} {label}Cuts {minimum} (by decide +kernel) (by decide +kernel)
'''
    source+='''
theorem low : LocalCost blockSix 14 :=
  from_tables blockSix center left right 4 5 5
    (by decide +kernel) centerCost leftCost rightCost
'''
    for a,b,name in [(True,False,'one'),(False,True,'two'),(True,True,'both')]:
        selection=chosen|({0} if a else set())|({1} if b else set())
        source+=f'''
def {name}Set (x : Fin 37) : Bool := {form(selection)}.contains x.val
theorem {name} : Choice blockSix 14 {str(a).lower()} {str(b).lower()} {name}Set := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 37) index_mem blockSix.edge {name}Set 6 4 sym
    (by decide +kernel) (by decide +kernel)
'''
    return source+'''
theorem cert : Certified blockSix 14 := by
  refine ⟨sym,irr,by decide,⟨2,by decide,by decide⟩,low,?_⟩
  intro p q h
  cases p <;> cases q
  · simp at h
  · exact ⟨_,two⟩
  · exact ⟨_,one⟩
  · exact ⟨_,both⟩

end FamilySix
end Linial
'''


if __name__=='__main__':
    data=generate().encode('utf8')
    if sys.argv[1:]==['--check']:
        if data!=Path(__file__).with_name('FamilySix.lean').read_bytes():
            sys.exit('Generated table differs from FamilySix.lean')
        print('FamilySix.lean matches the generated table.')
    elif not sys.argv[1:]:
        sys.stdout.buffer.write(data)
    else:
        sys.exit('Use --check or redirect standard output to a new file.')
