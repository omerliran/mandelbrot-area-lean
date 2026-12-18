module

public import MandelbrotArea.SharpObjective
public import MandelbrotArea.ThetaQuadratic
public import MandelbrotArea.DirectPrograms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Encoding the numerator and its complement in a finite list of quadratic equations
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open PureZeta Explicit ArithmeticTerm LatticeTheta
open Circuit (Program)
open Circuit.Value (var const)

variable {f : ℕ → ℕ} {S : ℝ}

@[expose] public def observes (f : ℕ → ℕ) (x : Fin 4 → ℕ) :=
  x 1 = f (x 0) ∧ x 3 = 4^(x 0) ∧ x 1 + x 2 + 1 = x 3 * 128

@[expose] public def compiled (p : MapsRows f) : Program f :=
  let u := Pack.scalar (Term.const 1) Term.input
  Program.compile (show Term f from (p u).single).eliminate

@[expose] public def device (p : MapsRows f) : Circuit.Test (observes f) := by
  let v := fun i : Fin 4 ↦ var i
  let a := (compiled p).test (v 0) (v 1)
  let b := Circuit.power (const 4) (v 0) (v 3)
  let c := (((v 1).add (v 2)).add (const 1)).eq ((v 3).mul (const 128))
  exact a.and (b.and c)

public abbrev States (p : MapsRows f) := Fin 4 ⊕ Fin (device p).size
public abbrev Registers (p : MapsRows f) := States p ⊕ Fin (Graph.sides (device p).cost).size

@[expose] public def tests (p : MapsRows f) : List (Gate (Registers p)) :=
  (Graph.sides (device p).cost).equal

@[expose] public def pin (p : MapsRows f) (i : Fin 4) : Registers p := .inl (.inl i)
@[expose] public def inputs (p : MapsRows f) (x : Registers p → ℕ) := x ∘ pin p

public lemma test_spec (p : MapsRows f) (x : Fin 4 → ℕ) :
    observes f x ↔ ∃ v, valid v (tests p) ∧ inputs p v = x := by
  rw [(device p).spec]
  constructor
  · rintro ⟨w,h⟩
    let a := Sum.elim x w
    let b := (Graph.sides (device p).cost).values a
    exact ⟨Sum.elim a b,(Graph.valid_sides _ a b).mpr ⟨h,rfl⟩,rfl⟩
  rintro ⟨v,t,rfl⟩
  let a : States p → ℕ := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  have e : Sum.elim a b = v := by funext i;cases i <;> rfl
  have h := ((Graph.valid_sides (device p).cost a b).mp (by rw [e];exact t)).1
  have j : Sum.elim (inputs p v) (a ∘ Sum.inr) = a := by funext i;cases i <;> rfl
  exact ⟨a ∘ Sum.inr,by rw [j];exact h⟩

public lemma ratio_row {x : Fin 4 → ℕ} (e : observes f x) :
    128*ratio (x 1) (x 2) = mass f (x 0) := by
  have s : (x 1:ℝ) + x 2 + 1 = (4:ℝ)^x 0*128 := by
    exact_mod_cast e.2.2.trans (congrArg (· * 128) e.2.1)
  rw [ratio,s,e.1,mass]
  field_simp

public lemma row (h : Below f S) (d : S < 128) (n : ℕ) :
    ∃ x, observes f x ∧ x 0 = n := by
  have q := (h.bound n).trans_lt d
  rw [mass,div_lt_iff₀ (by positivity),mul_comm] at q
  have e : f n < 4^n*128 := by exact_mod_cast q
  refine ⟨![n,f n,4^n*128-f n-1,4^n],⟨rfl,rfl,?_⟩,rfl⟩
  change f n + (4^n*128-f n-1) + 1 = 4^n*128
  omega

end
end MandelbrotArea.Sharp
