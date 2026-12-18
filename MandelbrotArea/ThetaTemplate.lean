module

public import MandelbrotArea.ThetaQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Templates for a prescribed number of successes

The distinguished parameter s remains free. The first two lattice
coordinates are the level n and a serial number j. For each j below
the arithmetic quota there is exactly one valid lattice point.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open Circuit (Program Value)
open ArithmeticTerm (Term)

variable {α : Type} {m k : ℕ}

@[expose] public def put (s : ℕ) (x : α → ℕ) (i : Option α) := i.elim s x

@[expose] public def input (s n : ℕ) := (s+n+1)^2+s

public lemma input_pair (s n : ℕ) : input s n = Nat.pair s (s+n+1) := by
  rw [input,pow_two,Nat.pair,ite_eq_left (by omega)]

@[expose] public def request (d : ℕ → ℕ → ℕ) (a : ℕ) :=
  d a.unpair.1 (a.unpair.2 - a.unpair.1 - 1)

public lemma get_request (d : ℕ → ℕ → ℕ) (s n : ℕ) :
    request d (input s n) = d s n := by
  rw [input_pair,request,Nat.unpair_pair]
  congr 1
  omega

@[expose] public def wants (d : ℕ → ℕ → ℕ) (x : Option (Fin 2) → ℕ) :=
  x (some 1) < d (x none) (x (some 0))

variable {d : ℕ → ℕ → ℕ}

@[expose] public def checker (p : Program (request d)) : Circuit.Test (wants d) := by
  let w := Value.var (Sum.inr 0 : Option (Fin 2) ⊕ Fin 1)
  let v (i : Option (Fin 2)) := Value.var (Sum.inl i : Option (Fin 2) ⊕ Fin 1)
  let a := ((((v none).add (v (some 0))).add (.const 1)).pow 2).add (v none)
  let t := (p.test a w).and ((v (some 1)).lt w)
  refine (t.one ?_).congr ?_
  · intro x u y r s
    exact r.1.trans s.1.symm
  · intro x
    change (∃ b, b = request d (input (x none) (x (some 0))) ∧ x (some 1) < b) ↔ _
    simp [get_request,wants]

public structure Template where
  m : ℕ
  tests : List (Gate (Option (Fin (2+m))))

@[expose] public def Template.Accept (t : Template) (s : ℕ) (x : Fin (2+t.m) → ℕ) :=
  valid (put s x) t.tests

@[expose] public def Template.Spec (t : Template) (d : ℕ → ℕ → ℕ) :=
  ∀ (s : ℕ) (x : Fin 2 → ℕ),
    ((∃ y, t.Accept s (join x y)) ↔ x 1 < d s (x 0)) ∧
    ∀ u v, t.Accept s (join x u) → t.Accept s (join x v) → u=v

@[expose] public def wire :
    (Option (Fin 2) ⊕ Fin m) ⊕ Fin k → Option (Fin (2+(m+k)))
  | .inl (.inl i) => i.map first
  | .inl (.inr j) => some (last (first j))
  | .inr j => some (last (last j))

public lemma wired (s : ℕ) (x : Fin 2 → ℕ) (v : Fin (m+k) → ℕ) :
    put s (join x v) ∘ wire (m:=m) (k:=k) =
      Sum.elim (Sum.elim (put s x) (v ∘ first)) (v ∘ last) := by
  funext j
  rcases j with ((_|i)|j)|j
  · rfl
  · exact congrFun (join_first x v) i
  · exact congrFun (join_last x v) _
  · exact congrFun (join_last x v) _

@[expose] public def expand (p : Circuit.Test (wants d)) : Template :=
  ⟨p.size+(Graph.sides p.cost).size,(Graph.sides p.cost).equal.map (Gate.map wire)⟩

public theorem expanded (p : Circuit.Test (wants d)) : (expand p).Spec d := by
  intro s x
  let a := Graph.sides p.cost
  let X := put s x
  have h (v : Fin (p.size+a.size) → ℕ) :
      (expand p).Accept s (join x v) ↔
      PolynomialGrid.evalZ p.cost (Sum.elim X (v ∘ first)) = 0 ∧
      v ∘ last = a.values (Sum.elim X (v ∘ first)) := by
    unfold Template.Accept expand
    dsimp only
    rw [valid_map,wired,Graph.valid_sides]
  constructor
  · change _ ↔ wants d X
    rw [p.spec]
    constructor
    · rintro ⟨v,y⟩
      exact ⟨_,((h v).mp y).1⟩
    · rintro ⟨u,z⟩
      refine ⟨join u (a.values (Sum.elim X u)), (h _).mpr ?_⟩
      rw [join_first,join_last]
      exact ⟨z,rfl⟩
  · intro u v y z
    obtain ⟨b,c⟩ := (h u).mp y
    obtain ⟨e,f⟩ := (h v).mp z
    have j := p.unique X _ _ b e
    rw [j] at c
    exact joined j (c.trans f.symm)

@[expose] public def template (p : Term (request d)) : Template :=
  expand (checker (Program.compile p.eliminate))

public theorem template_spec (p : Term (request d)) : (template p).Spec d :=
  expanded _

end
end MandelbrotArea.LatticeTheta
