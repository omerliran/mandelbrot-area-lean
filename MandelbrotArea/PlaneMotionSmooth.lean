module

public import MandelbrotArea.PlaneMotionAverages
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

/-!
# Entire disk integrals from almost everywhere conformality
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Motion

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
/-- Disk integral with a moving center. -/
@[expose] public def moving (f : ℂ → ℂ) (R : ℝ) (x : ℂ) :=
  ∫ z in closedBall x R, f z

public lemma translate (f : ℂ → ℂ) (x z : ℂ) (R : ℝ) :
    moving f R (x+z) = ∫ y in closedBall x R, f (y+z) := by
  unfold moving
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← integral_add_right_eq_self _ z]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y ↦ by simp [indicator,mem_closedBall,dist_add_right])

/-- If complex differentiability holds almost everywhere, the integral over
a fixed-radius disk is an entire function of its center. -/
public theorem SquareBound.entire [IsLocallyFiniteMeasure μ]
    (h : SquareBound f μ C) (d : Continuous f)
    (m : ∀ᵐ z ∂volume, DifferentiableAt ℂ f z) (R : ℝ) :
    Differentiable ℂ (moving f R) := by
  intro x
  have b : ∀ᵐ y ∂volume.restrict (closedBall x R),
      Tendsto (fun z ↦ quotient f z y) (𝓝[≠] 0) (𝓝 (deriv f y)) := by
    filter_upwards [ae_restrict_of_ae m] with y j
    simpa only [quotient,div_eq_inv_mul,smul_eq_mul] using j.hasDerivAt.tendsto_slope_zero
  let K := C*π*μ.real (closedBall x (R+1))
  have u : 0 ≤ K := mul_nonneg (mul_nonneg h.1.le Real.pi_pos.le) measureReal_nonneg
  have k : ∀ᶠ z in 𝓝[≠] (0:ℂ), (∫ y in closedBall x R, ‖quotient f z y‖^2) ≤ K := by
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds (0:ℂ) one_pos)] with z e q
    exact h.square_integral d x R e (by simpa [mem_closedBall] using q)
  obtain ⟨v,w⟩ := integral_limit (isCompact_closedBall x R) (quotient_cont d) b u k
  refine (show HasDerivAt (moving f R) v x from hasDerivAt_iff_tendsto_slope_zero.mpr ?_).differentiableAt
  apply w.congr'
  filter_upwards with z
  dsimp only [quotient]
  rw [integral_div,integral_sub _ _,translate,smul_eq_mul,div_eq_inv_mul]
  · rfl
  · exact (d.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  · exact d.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

public lemma area (x : ℂ) (p : 0 < R) :
    volume.real (closedBall x R) = R^2*π := by
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal,NNReal.coe_real_pi]

public lemma moving_bound (d : Continuous f) (p : 0 < R)
    (h : ∀ z ∈ closedBall x R, ‖f z - a‖ ≤ B) :
    ‖moving f R x - (R^2*π) • a‖ ≤ B * (R^2*π) := by
  rw [← area x p,← setIntegral_const]
  unfold moving
  rw [← integral_sub (d.continuousOn.integrableOn_compact (isCompact_closedBall x R))
    (continuousOn_const.integrableOn_compact (isCompact_closedBall x R))]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top h

public lemma moving_constant (d : Continuous f) (p : 0 < R)
    (h : ∀ z, ‖f z - z‖ ≤ B) (e : Differentiable ℂ (moving f R)) :
    ∀ x y : ℂ, moving f R x - (R^2*π) • x = moving f R y - (R^2*π) • y := by
  let g := fun x ↦ moving f R x - (R^2*π) • x
  have u : Differentiable ℂ g := by unfold g; fun_prop
  apply u.apply_eq_apply_of_bounded
  refine isBounded_iff_forall_norm_le.mpr ⟨(B+R)*(R^2*π),?_⟩
  rintro _ ⟨x,rfl⟩
  refine moving_bound d p (fun z m ↦ ?_)
  rw [← dist_eq_norm]
  exact (dist_triangle _ z _).trans (add_le_add (by rw [dist_eq_norm]; exact h _) (mem_closedBall.mp m))

/-- A square bound suffices for rigidity of a homeomorphism of bounded
displacement which is complex differentiable almost everywhere. -/
public theorem SquareBound.translation [IsLocallyFiniteMeasure μ] (k : SquareBound H μ C)
     (m : ∀ z, ‖H z - z‖ ≤ B)
    (e : ∀ᵐ z ∂volume, DifferentiableAt ℂ H z) :
    ∀ x y, H x - x = H y - y := by
  have u := H.continuous
  intro x y
  by_contra j
  let D := ‖(H x-x)-(H y-y)‖
  have p : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr j)
  have a (z) : ∀ᶠ t in 𝓝 z, ‖H t-H z‖ ≤ D/4 := by
    filter_upwards [Metric.continuousAt_iff'.mp (u.continuousAt (x:=z)) (D/4)
      (by positivity)] with t r
    rw [← dist_eq_norm]
    exact r.le
  obtain ⟨r,s,b⟩ := nhds_basis_closedBall.mem_iff.mp (a x)
  obtain ⟨r',s',b'⟩ := nhds_basis_closedBall.mem_iff.mp (a y)
  let R := min r r'
  have q : 0 < R := lt_min s s'
  let A := R^2*π
  have w : 0 < A := by unfold A; positivity
  have f := moving_constant u q m (k.entire u e R) x y
  have l := moving_bound (f:=H) (x:=x) (a:=H x) (B:=D/4) u q
    (fun z t ↦ b (closedBall_subset_closedBall (min_le_left _ _) t))
  have l' := moving_bound (f:=H) (x:=y) (a:=H y) (B:=D/4) u q
    (fun z t ↦ b' (closedBall_subset_closedBall (min_le_right _ _) t))
  have g : A • ((H x-x)-(H y-y)) =
      (moving H R y - A • H y) - (moving H R x - A • H x) := by
    unfold A
    rw [smul_sub,smul_sub,smul_sub]
    rw [sub_eq_iff_eq_add.mp f]
    abel
  have i : A*D ≤ (D/4)*A + (D/4)*A := by
    rw [show A*D = ‖A • ((H x-x)-(H y-y))‖ by rw [norm_smul,Real.norm_of_nonneg w.le],g]
    exact (norm_sub_le _ _).trans (add_le_add l' l)
  nlinarith [mul_pos p w]

public theorem SquareBound.parameter_eq [IsLocallyFiniteMeasure μ] (h : SquareBound H μ C)
     (m : ∀ z, ‖H z - z‖ ≤ B)
    (e : ∀ᵐ z ∂volume, DifferentiableAt ℂ H z)
    (q : ∀ z, H (quad a z) = quad b (H z)) : a = b := by
  have j (t) : H t = H 0 + t :=
    sub_eq_iff_eq_add.mp (by simpa using h.translation m e t 0)
  have u := q 0
  have v := q 1
  simp only [quad,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add,one_pow] at u v
  rw [j a] at u
  rw [j (1+a),j 1] at v
  have z : H 0 = 0 := by linear_combination (u-v)/2
  simpa [z] using u

/-- A plane homeomorphism joining two slices of a holomorphic motion
with bounded displacement is a translation if it is complex differentiable
almost everywhere. No distributional regularity theorem is required. -/
public theorem Joined.translation (h : Joined H) (m : ∀ z, ‖H z - z‖ ≤ B)
    (e : ∀ᵐ z ∂volume, DifferentiableAt ℂ H z) :
    ∀ x y, H x - x = H y - y := by
  obtain ⟨μ,C,v,k⟩ := h.bound
  exact k.translation m e

public theorem Joined.parameter_eq (h : Joined H) (m : ∀ z, ‖H z - z‖ ≤ B)
    (e : ∀ᵐ z ∂volume, DifferentiableAt ℂ H z)
    (q : ∀ z, H (quad a z) = quad b (H z)) : a = b := by
  obtain ⟨μ,C,v,k⟩ := h.bound
  exact k.parameter_eq m e q

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
