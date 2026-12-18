module

public import MandelbrotArea.PeriodicAverages
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Arbitrarily large upper mean squares at every infinitely renormalizable parameter

One result concerns signed traces. The other concerns inverse-square
sums of exact-period multipliers, with no repetitions.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

open scoped Classical

public lemma mass_off_multiples (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (fun n : ℕ ↦ if q ∣ n then 0 else squareMass c n / n) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (omit_summable s v)
  · intro n
    split_ifs
    · exact le_rfl
    exact div_nonneg (mass_nn _ _) (by positivity)
  intro n
  split_ifs with p
  · exact div_nonneg (local_nn _ _ _) (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  exact fun z m ↦ Finset.mem_filter.mpr ⟨exact_fixed m,fun t ↦ p t.1⟩

public theorem high_mean {F : ℕ → ℝ} (s : InfiniteReturns c) (p : 0 < t)
    (w : ∃ᶠ n : ℕ in atTop, t*n < ∑ j ∈ Finset.range n, F (j+1))
    (d : ∀ q U V, Level c q U V → Summable (fun n : ℕ ↦ if q ∣ n then 0 else F n / n))
    (B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B*n < ∑ j ∈ Finset.range n, F (j+1)^2 := by
  obtain ⟨b,h⟩ := exists_nat_gt (B/(t/2)^2)
  obtain ⟨q,l,U,V,v⟩ := frequently_atTop.mp (infinite_iff.mp s) b
  have u := (div_lt_iff₀ (by positivity : 0 < (t/2)^2)).mp
    (h.trans_le (show (b:ℝ) ≤ q by exact_mod_cast l))
  apply (multiple_spikes v.pos p (d q U V v) w).mono
  intro n e
  exact ((mul_le_mul_of_nonneg_right u.le (Nat.cast_nonneg n)).trans_lt e).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _))

public theorem trace_spikes (s : InfiniteReturns c) (B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B*n < ∑ j ∈ Finset.range n, ‖trace (j+1) c‖^2 := by
  obtain ⟨_,p,w⟩ := absolute_means
  exact high_mean (F:=fun i ↦ ‖trace i c‖) s p (w c s) (fun _ _ _ ↦ off_multiples s) B

public theorem mass_spikes (s : InfiniteReturns c) (B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B*n < ∑ j ∈ Finset.range n, (squareMass c (j+1))^2 := by
  obtain ⟨_,p,w⟩ := pressure
  exact high_mean s p (w c s) (fun _ _ _ ↦ mass_off_multiples s) B

public theorem unbounded_mass (s : InfiniteReturns c) (B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B < squareMass c n := by
  by_contra! h
  obtain ⟨N,v⟩ := eventually_atTop.mp h
  obtain ⟨C,r⟩ := ((Finset.range N).finite_toSet.image (squareMass c)).bddAbove
  have d (n) : squareMass c n ≤ max B C := by
    rcases le_or_gt N n with l|l
    · exact (v n l).trans (le_max_left _ _)
    exact (r ⟨n,Finset.mem_range.mpr l,rfl⟩).trans (le_max_right _ _)
  obtain ⟨n,k⟩ := (mass_spikes s ((max B C)^2)).exists
  apply k.not_ge
  rw [mul_comm]
  simpa only [Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.range n) (fun i ↦ (squareMass c (i+1))^2) ((max B C)^2)
      (fun _ _ ↦ pow_le_pow_left₀ (mass_nn _ _) (d _) 2)

end
end MandelbrotArea.Periods.Susceptibility
