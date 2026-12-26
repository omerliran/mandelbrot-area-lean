module

public import MandelbrotArea.TipCountInject
public import MandelbrotArea.TipCountProject
public import MandelbrotArea.TipCountVisits
public import MandelbrotArea.TipCountTimes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bounding the number of lift endpoints by critical visits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}

/-- A free sign is possible only on a visit to zero. This counts
the actual possible terminal values with the starting point fixed. -/
public theorem tipValues_count (c : Cycles m x P)
    (mγ : ∀ t, t ≠ 0 → γ t ∉ labels m x) (a : ℂ) (j : ℕ) :
    (tipValues x P j a γ).ncard ≤ 2 ^ (criticalTimes x P j a).card := by
  induction j generalizing a with
  | zero =>
    have b : tipValues x P 0 a γ ⊆ {γ 1} := fun _ v => tipValues_off v
    simpa [criticalTimes] using ncard_le_ncard b
  | succ j ih =>
    have h := ih ((P ∘ quad x) a)
    rw [criticalTimes_step,pow_add]
    by_cases e : a = 0
    · rw [ite_eq_left e,pow_one,mul_comm]
      exact (tipValues_double c (mγ 1 one_ne_zero) j a).trans (Nat.mul_le_mul_left 2 h)
    rw [ite_eq_right e,pow_zero,mul_one]
    exact (ncard_le_ncard_of_injOn (P ∘ quad x)
      (fun _ v => tipValues_step x P j a γ v) (tipValues_injective c mγ j e)
      (tipValues_finite x P j _ γ)).trans h

/-- Uniform bound for any block of at most n periods. -/
public theorem tipValues_periods (c : Cycles m x P)
    (mγ : ∀ t, t ≠ 0 → γ t ∉ labels m x) (a : ℂ) (q : j ≤ n*(m+1)) :
    (tipValues x P j a γ).ncard ≤ 2 ^ n :=
  (tipValues_count c mγ a j).trans (Nat.pow_le_pow_right (by norm_num)
    (criticalTimes_bound c a q))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
