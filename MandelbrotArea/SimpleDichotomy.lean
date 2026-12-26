module

public import MandelbrotArea.SimpleChain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The primitive and successive satellite alternatives for arbitrary returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

/-- An infinite tail of direct satellite contacts. Each child grouping
has the exact predecessor period and lies in the parent filled set
at residue zero. All punctured translates are connected. -/
public structure SatelliteNest (c : ℂ) (q : ℕ → ℕ) (U V : ℕ → Set ℂ) : Prop extends
    Nest c q U V where
  contact : ∀ j, ∃ x, Grouping c (q (j+1)) (U (j+1)) (q j) x ∧
    minimalPeriod (quad c) x = q j ∧ 1 < ‖deriv ((quad c)^[q j]) x‖ ∧
    piece c (q (j+1)) (U (j+1)) (q j) 0 ⊆ filled ((quad c)^[q j]) (U j)

/-- Exact dichotomy for the original Lean input. The satellite tail
retains every successive grouping period, even for crossed returns. -/
public theorem primitive_or_satellite (h : InfiniteReturns c) :
    PrimitiveInfinite c ∨
      ∃ (q : ℕ → ℕ) (U V : ℕ → Set ℂ), SatelliteNest c q U V := by
  obtain ⟨q,F,G,a,_⟩ := all_periods h
  let P (i : ℕ) := Primitive c (q i) (F i) (G i)
  by_cases b : ∃ᶠ i in atTop, P i
  · have inf : (ofPred P).Infinite := by
      refine infinite_of_forall_exists_gt fun n ↦ ?_
      obtain ⟨m,l,t⟩ := frequently_atTop.mp b (n+1)
      exact ⟨m,t,l⟩
    have rise := Nat.nth_strictMono inf
    exact .inl ⟨q ∘ Nat.nth P,F ∘ Nat.nth P,G ∘ Nat.nth P,a.strict.comp rise,
      fun j ↦ a.divides (rise (Nat.lt_succ_self j)),Nat.nth_mem_of_infinite inf,
      fun j ↦ a.nested (rise (Nat.lt_succ_self j))⟩
  obtain ⟨i,m⟩ := eventually_atTop.mp (not_frequently.mp b)
  refine .inr ⟨_,_,_,⟨a.tail i,?_⟩⟩
  intro j
  exact ((a.tail i).transition h j).resolve_left (m (i+(j+1)) (by omega))

end
end MandelbrotArea.Periods.Renorm.Coverage
