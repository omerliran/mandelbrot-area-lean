module

public import MandelbrotArea.PlaneMotionPointwise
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

/-!
# Almost everywhere differentiability from a pointwise area bound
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
public lemma approximate (h : ThickAt S x) (m : x ∈ S) (p : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ z ∈ S, dist z y ≤ ε * dist y x := by
  obtain ⟨k,t⟩ := exists_nat_gt (1/ε)
  obtain ⟨δ,j,v⟩ := h k
  have a := (div_lt_iff₀ p).mp t
  filter_upwards [ball_mem_nhds x (div_pos j p)] with y b
  rcases eq_or_ne y x with e|e
  · exact ⟨x,m,by simp [e]⟩
  refine v _ (mul_pos p (dist_pos.mpr e))
    ((lt_div_iff₀' p).mp (mem_ball.mp b)).le y ?_
  rw [dist_comm,← mul_assoc]
  exact le_mul_of_one_le_left dist_nonneg a.le

/-- A derivative computed within a Lipschitz piece at one of its
density points is the full derivative. -/
public lemma extend_deriv (d : HasFDerivWithinAt f D S x)
    (m : x ∈ S) (t : ThickAt S x) (i : S ⊆ Piece f n) :
    HasFDerivAt f D x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε p
  let B := (n:ℝ) + ‖D‖
  have b : 0 ≤ B := by unfold B; positivity
  let α := min 1 (ε/2/(B+1))
  have q : 0 < α := by unfold α; positivity
  have a : B * α ≤ ε/2 := by
    have h : α ≤ ε/2/(B+1) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) q.le).trans
      ((le_div_iff₀' (by positivity : 0 < B+1)).mp h)
  have k := eventually_nhdsWithin_iff.mp (d.isLittleO.def (show 0 < ε/4 by positivity))
  obtain ⟨δ,h,u⟩ := Metric.mem_nhds_iff.mp k
  have l : ∀ᶠ y in 𝓝 x, (n:ℝ) * dist y x < 1 := by
    apply (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)).eventually_lt
      continuousAt_const
    simp
  filter_upwards [approximate t m q,ball_mem_nhds x (half_pos h),l] with y g s v
  obtain ⟨z,w,j⟩ := g
  have e := j.trans (mul_le_of_le_one_left dist_nonneg (show α ≤ 1 from min_le_left _ _))
  have r : dist z x ≤ 2 * dist y x := by linarith [dist_triangle z y x]
  have u₁ := u (mem_ball.mpr (r.trans_lt (by linarith [mem_ball.mp s]))) w
  have u₂ := Piece.small (i w) ((mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)).trans_lt v)
  rw [dist_eq_norm,norm_sub_rev] at u₂
  rw [← dist_eq_norm z x] at u₁
  have u₃ := D.le_opNorm (y-z)
  rw [← dist_eq_norm,dist_comm] at u₃
  have H : (n:ℝ) * dist z y + ‖D‖ * dist z y ≤ ε/2 * dist y x := by
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left j b).trans ((mul_assoc _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right a dist_nonneg))
  have R : f y - f x - D (y-x) = f z - f x - D (z-x) + (f y-f z) - D (y-z) := by
    rw [map_sub,map_sub,map_sub]
    abel
  rw [R,← dist_eq_norm y x]
  refine (norm_sub_le _ _).trans ?_
  linarith only [norm_add_le (f z-f x-D (z-x)) (f y-f z),u₂,u₃,u₁,H,
    mul_le_mul_of_nonneg_left r p.le]

/-- Equality on a set at a density point identifies real differentials. -/
public lemma same_deriv (t : ThickAt S x) (m : x ∈ S) (h : EqOn f g S)
    (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    fderiv ℝ f x = fderiv ℝ g x := by
  have l : HasFDerivWithinAt (fun _ : ℂ ↦ (0:ℂ))
      (fderiv ℝ f x - fderiv ℝ g x) S x := by
    refine (a.hasFDerivAt.sub b.hasFDerivAt).hasFDerivWithinAt.congr ?_ ?_
    · exact fun _ w ↦ (sub_eq_zero.mpr (h w)).symm
    exact (sub_eq_zero.mpr (h m)).symm
  have k : S ⊆ Piece (fun _ ↦ 0) 0 := fun _ _ ↦ by simp [Piece]
  exact sub_eq_zero.mp ((extend_deriv l m t k).unique (hasFDerivAt_const (0:ℂ) x))

public theorem SquareBound.differentiable [IsLocallyFiniteMeasure μ]
    (h : SquareBound f μ C) (d : Continuous f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := by
  have k (n : ℕ) : ∀ᵐ x ∂volume, x ∈ Piece f n → DifferentiableAt ℝ f x := by
    filter_upwards [(piece_lipschitz f n).ae_differentiableWithinAt_of_mem,
      (ae_restrict_iff' (piece_closed d n).measurableSet).mp (thick_ae (Piece f n))]
      with x g v t
    exact ⟨_,extend_deriv (g t).hasFDerivWithinAt t (v t) Subset.rfl⟩
  filter_upwards [h.pieces,ae_all_iff.mpr k] with x p q
  obtain ⟨n,m⟩ := p
  exact q _ m

public theorem Joined.differentiable (h : Joined H) : ∀ᵐ x ∂volume, DifferentiableAt ℝ H x := by
  obtain ⟨μ,C,i,k⟩ := h.bound
  exact k.differentiable H.continuous

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
