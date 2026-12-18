module

public import MandelbrotArea.PerturbEnergy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Total variation of a countable family with bounded energy
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {ι : Type*} {W : ι → ℝ} {A : ι → ℂ → ℂ} {B : ℝ}

public structure Energy (W : ι → ℝ) (A : ι → ℂ → ℂ) (B : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ W i
  analytic : ∀ i, AnalyticOnNhd ℂ (A i) (ball 0 1)
  bound : ∀ z, ‖z‖ < 1 → ∀ I : Finset ι, (∑ i ∈ I, W i * ‖A i z‖^2) ≤ B

namespace Energy
variable (h : Energy W A B)
include h

public lemma test (l : ‖x‖ < 1) (m : ‖z‖ < 1) (I : Finset ι) :
    ‖∑ i ∈ I, (W i:ℂ)*pair (A i x) (A i 0) (A i z)‖ ≤ 2*B := by
  refine (norm_sum_le _ _).trans ?_
  have f (i) : ‖(W i:ℂ)*pair (A i x) (A i 0) (A i z)‖ ≤
      W i * ‖A i z‖^2 + (W i * ‖A i x‖^2 + W i * ‖A i 0‖^2)/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg i)]
    linarith only [mul_le_mul_of_nonneg_left (pair_bound (A i x) (A i 0) (A i z)) (h.nonneg i)]
  refine (Finset.sum_le_sum (s:=I) fun i _ ↦ f i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  linarith only [h.bound _ l I,h.bound _ m I,h.bound 0 (by norm_num) I]

public lemma finite (l : ‖x‖ < 1) (I : Finset ι) :
    (∑ i ∈ I, |W i * ‖A i x‖^2 - W i * ‖A i 0‖^2|) ≤ 4*B*‖x‖ := by
  let f := fun i z ↦ (W i:ℂ)*pair (A i x) (A i 0) (A i z)
  let g := fun z ↦ ∑ i ∈ I, f i z
  have a : AnalyticOnNhd ℂ g (ball 0 1) := fun z hz ↦ Finset.analyticAt_fun_sum I
    (f:=f) (fun i _ ↦ analyticAt_const.mul (pair_analytic _ _ (h.analytic i z hz)))
  have t : MapsTo g (ball 0 1) (closedBall (g 0) (4*B)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      have b : ‖g z‖ ≤ 2*B := h.test l (mem_ball_zero_iff.mp hz) I
      have c : ‖g 0‖ ≤ 2*B := h.test l (by norm_num) I
      linarith only [b,c])
  have b := Complex.dist_le_div_mul_dist_of_mapsTo_ball a.differentiableOn t
    (mem_ball_zero_iff.mpr l)
  rw [div_one,dist_zero_right,dist_eq_norm] at b
  have e : (g x - g 0).re = ∑ i ∈ I, |W i * ‖A i x‖^2 - W i * ‖A i 0‖^2| := by
    unfold g
    rw [← Finset.sum_sub_distrib,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ weighted (h.nonneg i) _ _
  rw [← e]
  exact (Complex.re_le_norm _).trans b

public theorem variation (l : ‖x‖ < 1) :
    (∑' i, |W i * ‖A i x‖^2 - W i * ‖A i 0‖^2|) ≤ 4*B*‖x‖ :=
  Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (h.finite l)

end Energy

end
end MandelbrotArea.Periods.Perturbation
