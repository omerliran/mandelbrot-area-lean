module

public import MandelbrotArea.StationaryZoomProfile
public import MandelbrotArea.StationaryMarks
public import MandelbrotArea.StationaryTestChart
import MandelbrotArea.StationarySecond
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal parts at moving marks

The second derivative of the displacement determines the simple
coefficient in complex chart coordinates. Separation puts the rest
of the finite pole sum in a holomorphic remainder on a fixed disk.
-/

open Set Metric

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

variable (S : Focus)

/-- Common double-pole coefficient after normalization. -/
public abbrev α : ℝ := 1 / S.M

private lemma chart_slope (x : ℂ) : HasDerivAt S.Ψ S.ℓ x := by
  have d := ((hasDerivAt_id' x).const_mul S.ℓ).const_add (S.X S.h)
  rw [mul_one] at d
  exact d

/-- The displacement has one factor of the chart scale in its second derivative. -/
public lemma second_at {j : ℕ} (hj : j < S.p) :
    deriv (deriv S.v) (S.B j) = -S.μ * (S.ℓ * S.b j) := by
  have d : Differentiable ℂ S.F := fun z ↦ (state S.c z S.p).2.differentiableAt
  have dv : deriv S.v = fun x ↦ ((deriv S.F ∘ S.Ψ) x - 1) / (S.μ - 1) := by
    funext x
    have h := (((((d (S.Ψ x)).hasDerivAt.sub (hasDerivAt_id' _)).div_const
      (S.μ - 1)).comp x (S.chart_slope x)).div_const S.ℓ).deriv
    rw [mul_div_cancel_right₀ _ S.scale_ne] at h
    exact h
  have t := ((((d.deriv _).hasDerivAt.comp _ (S.chart_slope (S.B j))).sub_const 1).div_const
    (S.μ - 1)).deriv
  have nz : S.μ - 1 ≠ 0 := sub_ne_zero.mpr fun e ↦ S.lo.ne' (by rw [← Sample.μ,e,norm_one])
  rw [dv,t,B,S.psi_back,second S.toSample hj,div_eq_iff nz]
  ring

/-- In the nearest-neighbor chart the simple coefficients scale by ℓ. -/
public lemma q_poles (x : ℂ) :
    S.q x = (∑ i ∈ Finset.range S.p, pole (S.B i) (S.ℓ * S.b i) x) * (S.α : ℂ) := by
  rw [q,α,Complex.ofReal_div,Complex.ofReal_one,← mul_div_assoc,mul_one,
    pull,(S.chart_slope x).deriv,Sample.Q,differential,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have dx : S.Ψ x - S.X i = S.ℓ * (x - S.B i) := by
    rw [Ψ,B,back,mul_sub,mul_div_cancel₀ _ S.scale_ne]
    ring
  rw [pole,pole,dx,mul_pow,mul_add,← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 S.scale_ne),← mul_div_assoc,
    sq S.ℓ,mul_assoc,mul_div_mul_left _ _ S.scale_ne]

/-- Isolate the pole at a mark near the center of a fixed disk. -/
public theorem local_pole {a : ℂ} {j : ℕ} (hj : j < S.p) (near : dist (S.B j) a < 1/64) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball a (1/64)) ∧
      ∀ z ∈ ball a (1/64), z ≠ S.B j →
        S.q z = f z + (S.α : ℂ)/(z-S.B j)^2 +
          (-deriv (deriv S.v) (S.B j) / S.μ * (S.α : ℂ))/(z-S.B j) := by
  let R := fun z ↦ ∑ i ∈ (Finset.range S.p).erase j, pole (S.B i) (S.ℓ * S.b i) z
  have an : AnalyticOnNhd ℂ R (ball a (1/64)) := by
    intro z hz
    refine Finset.analyticAt_fun_sum (f := fun i ↦ pole (S.B i) (S.ℓ * S.b i)) _
      fun i hi ↦ ?_
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    have n : z - S.B i ≠ 0 := sub_ne_zero.mpr (by
      rintro rfl
      linarith only [S.separated (Finset.mem_range.mp mem) hj ne,mem_ball.mp hz,near,
        dist_triangle_right (S.B i) (S.B j) a])
    unfold pole
    exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ n)).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) n)
  refine ⟨fun z ↦ R z * (S.α : ℂ),fun z hz ↦ (an z hz).mul analyticAt_const,?_⟩
  intro z _ _
  have nz : S.μ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans S.lo)
  rw [S.q_poles,← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hj),add_mul,
    S.second_at hj,neg_mul,neg_neg,mul_div_cancel_left₀ _ nz,add_assoc]
  rw [pole,add_mul,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]

end
end MandelbrotArea.Periods.Stationary.Focus
