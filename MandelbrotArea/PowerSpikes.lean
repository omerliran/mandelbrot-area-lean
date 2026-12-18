module

public import MandelbrotArea.PowerBudget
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
# Unbounded upper mean square on components of divisible period

We may discard every exact period not divisible by a given return
time, even in rows whose indices are themselves multiples.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

variable {P : ℕ → Prop} [DecidablePred P]

@[expose] public def periodPart (c : ℂ) (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :=
  ∑ m ∈ n.divisors.filter P, exactPower m (n/m) c

public theorem period_error (s : InfiniteReturns c) (v : Level c q U V)
    (h : ∀ m, q ∣ m → P m) :
    Summable (fun n : ℕ ↦ ‖trace n c - periodPart c P n‖ / n) := by
  refine Summable.of_norm_bounded_eventually_nat (discarded_summable s v) ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [Real.norm_of_nonneg (by positivity),sum_exact (repelling s) p,periodPart,
    ← Finset.sum_filter_add_sum_filter_not n.divisors P,add_sub_cancel_left]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
  intro m a
  obtain ⟨l,b⟩ := Finset.mem_filter.mp a
  exact Finset.mem_filter.mpr ⟨l,mt (h m) b⟩

public theorem partial_means :
    ∃ t : ℝ, 0 < t ∧ ∀ {c : ℂ} {F : ℕ → ℂ}, InfiniteReturns c →
      Summable (fun n : ℕ ↦ ‖trace n c - F n‖ / n) →
      ∃ᶠ n : ℕ in atTop, t*n < ∑ j ∈ Finset.range n, ‖F (j+1)‖ := by
  obtain ⟨t,d,h⟩ := absolute_means
  refine ⟨t/2,half_pos d,?_⟩
  intro c F s l
  have e := (harmonic_small (F:=fun i ↦ ‖trace i c - F i‖) l).eventually_lt_const (half_pos d)
  apply ((h c s).and_eventually (e.and (eventually_gt_atTop 0))).mono
  intro n b
  obtain ⟨a,w,p⟩ := b
  rw [inv_mul_lt_iff₀ (by exact_mod_cast p : 0 < (n:ℝ))] at w
  have u := Finset.sum_le_sum (s:=Finset.range n) fun j _ ↦ norm_le_norm_sub_add
    (trace (j+1) c) (F (j+1))
  rw [Finset.sum_add_distrib] at u
  linarith only [a,w,u]

public theorem partial_spikes (s : InfiniteReturns c) {F : ℕ → ℂ}
    (e : Summable (fun n : ℕ ↦ ‖trace n c - F n‖ / n)) (B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B*n < ∑ j ∈ Finset.range n, ‖F (j+1)‖^2 := by
  obtain ⟨t,d,h⟩ := partial_means
  refine high_mean (F:=fun n ↦ ‖F n‖) s d (h s e) ?_ B
  intro q U V v
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) ?_
    ((off_multiples s v).add e)
  intro i
  split_ifs
  · exact add_nonneg le_rfl (by positivity)
  rw [← add_div,add_comm,norm_sub_rev]
  exact div_le_div_of_nonneg_right (norm_le_norm_sub_add _ _) (by positivity)

public theorem period_spikes (s : InfiniteReturns c) (v : Level c q U V)
    (h : ∀ m, q ∣ m → P m) (B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B*n < ∑ j ∈ Finset.range n,
      ‖∑ a ∈ (roots j).filter (fun a : ↑centers ↦ P (duration a)),
        kernel j a (fun z ↦ (c-z)⁻¹)‖^2 := by
  simp_rw [traced_periods (repelling s)]
  exact partial_spikes s (period_error s v h) B

public theorem divisible_spikes (s : InfiniteReturns c) (v : Level c q U V) (B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B*n < ∑ j ∈ Finset.range n,
      ‖∑ a ∈ (roots j).filter (fun a : ↑centers ↦ q ∣ duration a),
        kernel j a (fun z ↦ (c-z)⁻¹)‖^2 :=
  period_spikes (P:=fun i ↦ q ∣ i) s v (fun _ t ↦ t) B

end
end MandelbrotArea.Periods.Susceptibility
