module

public import MandelbrotArea.MomentDbarMoments
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Choose

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The antiholomorphic part of a real differential from circle moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace MomentDbar
open Motion
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
variable {p q : ℝ}
open Real (circleAverage)

@[expose] public def dz (D : ℂ →L[ℝ] ℂ) := (D 1 - I*D I)/2
@[expose] public def db (D : ℂ →L[ℝ] ℂ) := (D 1 + I*D I)/2

public lemma split (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    D z = dz D*z + db D*conj z := by
  have h : z.re • (1:ℂ) + z.im • I = z := by
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  have o : D z = D (z.re • (1:ℂ) + z.im • I) := congrArg D h.symm
  rw [o,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  simp only [dz,db,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  linear_combination z.im * D I * Complex.I_sq

public lemma complex_of_zero (h : HasFDerivAt f D x) (e : db D = 0) :
    DifferentiableAt ℂ f x := by
  have w : D = (ContinuousLinearMap.toSpanSingleton ℂ (dz D)).restrictScalars ℝ := by
    ext z
    rw [split D z,e,zero_mul,add_zero,mul_comm]
    rfl
  rw [w] at h
  exact ⟨_,hasFDerivAt_iff_isLittleO.mpr h.isLittleO⟩

private lemma linear_moment (D : ℂ →L[ℝ] ℂ) (x a : ℂ) (p : 0 < r) :
    moment (fun z ↦ a + D (z-x)) x r = db D * (r:ℂ)^2 := by
  let P := fun z : ℂ ↦ (z-x)*a + dz D*(z-x)^2 + db D * (r:ℂ)^2
  have g : Differentiable ℂ P := by unfold P; fun_prop
  have m : moment (fun z ↦ a + D (z-x)) x r = circleAverage P x r := by
    apply Real.circleAverage_congr_sphere
    intro z u
    have l := Complex.conj_mul' (z-x)
    rw [mem_sphere_iff_norm.mp u,abs_of_pos p] at l
    unfold P
    dsimp only
    rw [split D (z-x)]
    linear_combination db D * l
  rw [m,(g.diffContOnCl).circleAverage]
  simp [P]

public lemma normalized_moment (d : Continuous f) (h : HasFDerivAt f D x) :
    Tendsto (fun r : ℝ ↦ moment f x r / (r:ℂ)^2) (𝓝[>] 0) (𝓝 (db D)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε q
  obtain ⟨δ,p,u⟩ := Metric.mem_nhds_iff.mp (h.isLittleO.def (half_pos q))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p)]
    with r b i
  have k : 0 < r := b
  let A := fun z : ℂ ↦ (z-x)*f z
  let B := fun z : ℂ ↦ (z-x)*(f x + D (z-x))
  have a : Continuous A := by unfold A; fun_prop
  have c : Continuous B := by unfold B; fun_prop
  have m : ‖circleAverage A x r - circleAverage B x r‖ ≤ ε/2*r^2 := by
    rw [← Real.circleAverage_sub (a.continuousOn.circleIntegrable k.le)
      (c.continuousOn.circleIntegrable k.le)]
    refine Real.norm_circleAverage_le_circleAverage_norm.trans
      (Real.circleAverage_mono_on_of_le_circle
        ((a.sub c).norm.continuousOn.circleIntegrable k.le) ?_)
    intro z t
    rw [abs_of_pos k] at t
    have e := u (mem_ball.mpr ((mem_sphere.mp t).trans_lt i))
    change ‖f z - f x - D (z-x)‖ ≤ ε/2 * ‖z-x‖ at e
    rw [mem_sphere_iff_norm.mp t] at e
    change ‖(z-x)*f z - (z-x)*(f x+D (z-x))‖ ≤ _
    rw [← mul_sub,← sub_sub,norm_mul,mem_sphere_iff_norm.mp t]
    exact (mul_le_mul_of_nonneg_left e k.le).trans_eq (by ring)
  change ‖moment f x r - moment (fun z ↦ f x + D (z-x)) x r‖ ≤ _ at m
  rw [linear_moment D _ _ k] at m
  rw [dist_eq_norm,div_sub' (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr k.ne')),
    mul_comm _ (db D),norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg k.le,
    div_lt_iff₀ (sq_pos_of_pos k)]
  exact m.trans_lt (mul_lt_mul_of_pos_right (half_lt_self q) (sq_pos_of_pos k))

end MomentDbar
end
end MandelbrotArea.Periods.Parapuzzle
