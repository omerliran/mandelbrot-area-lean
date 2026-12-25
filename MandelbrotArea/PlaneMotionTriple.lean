module

public import MandelbrotArea.HolonomyNull
public import MandelbrotArea.Density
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
# Controlling displacement by the area of an image disk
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
open Renorm.Visits.Punctures

/-- Endpoints of a motion which fills the plane at those two slices.
The intervening slices need not be onto. -/
@[expose] public def Joined (H : ℂ ≃ₜ ℂ) : Prop :=
  ∃ (F : ℂ → ℂ → ℂ) (c : ℂ) (R : ℝ) (a b : ℂ), a ∈ ball c R ∧ b ∈ ball c R ∧
    (∀ z, AnalyticOnNhd ℂ (fun t ↦ F t z) (ball c R)) ∧
    (∀ t ∈ ball c R, Injective (F t)) ∧ (∀ z, F a z = z) ∧ ∀ z, F b z = H z

public lemma Joined.symm (h : Joined H) : Joined H.symm := by
  obtain ⟨F,c,R,a,b,p,q,d,j,g,k⟩ := h
  refine ⟨fun t z ↦ F t (H.symm z),c,R,b,a,q,p,fun z ↦ d _,fun t l ↦
    (j t l).comp H.symm.injective,?_,fun _ ↦ g _⟩
  intro z
  exact (k _).trans (H.apply_symm_apply _)

public lemma Joined.null_iff (h : Joined H) (X : Set ℂ) : volume (H '' X) = 0 ↔ volume X = 0 := by
  obtain ⟨F,c,R,a,b,p,q,d,j,g,k⟩ := h
  have l := null_slices (F:=F) (Z:=X) isOpen_ball (convex_ball _ _).isPreconnected
    (fun _ _ ↦ d _) (fun _ m ↦ (j _ m).injOn) q p
  rw [show F a = id from funext g,show F b = H from funext k,image_id] at l
  exact l

/-- Weak quasisymmetry via Schottky estimates for normalized triples. -/
public theorem Joined.scaled (h : Joined H) (b₀ : 1 ≤ B) :
    ∃ C ≥ 1, ∀ x y z, dist x y ≤ B * dist x z → dist (H x) (H y) ≤ C * dist (H x) (H z) := by
  obtain ⟨F,c,R,a,b,p,q,d,j,g,k⟩ := h
  let r := max (dist a c) (dist b c)
  have s : 0 < R-r := sub_pos.mpr (max_lt (mem_ball.mp p) (mem_ball.mp q))
  let L := 2*r/(R-r)
  have v : Core c R r (R-r) L :=
    ⟨s,(sub_add_cancel _ _).le,(mul_div_cancel₀ _ s.ne').ge⟩
  have u := cost_one b₀ L
  refine ⟨cost L B,u,fun x y z m ↦ ?_⟩
  by_cases e : x = y
  · rw [e,dist_self]
    exact mul_nonneg (zero_le_one.trans u) dist_nonneg
  by_cases l : x = z
  · rw [← l,dist_self,mul_zero] at m
    exact ((dist_pos.mpr e).not_ge m).elim
  by_cases i : y = z
  · rw [i]
    exact le_mul_of_one_le_left dist_nonneg u
  let f := fun t ↦ (F t x-F t y)/(F t x-F t z)
  have A (t) (w : t ∈ ball c R) : F t x-F t z ≠ 0 :=
    sub_ne_zero.mpr (fun r ↦ l (j t w r))
  have t : Omits f c R := by
    refine ⟨fun y h ↦ ((d _ _ h).sub (d _ _ h)).div
      ((d _ _ h).sub (d _ _ h)) (A y h),?_,?_⟩
    · exact fun y h ↦ div_ne_zero (sub_ne_zero.mpr fun r ↦ e (j y h r)) (A _ h)
    intro t h r
    exact i (j t h (sub_right_inj.mp ((div_eq_one_iff_eq (A t h)).mp r)))
  have n : ‖f a‖ ≤ B := by
    unfold f
    rw [g,g,g,norm_div,← dist_eq_norm,← dist_eq_norm,div_le_iff₀ (dist_pos.mpr l)]
    exact m
  have m₁ : a ∈ closedBall c r := mem_closedBall.mpr (le_max_left _ _)
  have m₂ : b ∈ closedBall c r := mem_closedBall.mpr (le_max_right _ _)
  have P := v.apply m₁ m₂ t b₀ n
  unfold f at P
  rw [k,k,k,norm_div,← dist_eq_norm,← dist_eq_norm,
    div_le_iff₀ (dist_pos.mpr (H.injective.ne l))] at P
  exact P

public theorem Joined.triples (h : Joined H) :
    ∃ C > 0, ∀ x y z, dist x y ≤ dist x z → dist (H x) (H y) ≤ C * dist (H x) (H z) := by
  obtain ⟨C,u,k⟩ := h.scaled (le_refl 1)
  exact ⟨C,one_pos.trans_le u,fun x y z m ↦ k x y z (by rwa [one_mul])⟩

/-- A local square bound using a single locally finite measure. -/
@[expose] public def SquareBound (f : ℂ → ℂ) (μ : Measure ℂ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y, dist (f x) (f y) ^ 2 ≤ C * μ.real (closedBall x (dist x y))

public theorem bound_of_triples (h : ∃ C > 0, ∀ x y z, dist x y ≤ dist x z →
    dist (H x) (H y) ≤ C * dist (H x) (H z)) :
    ∃ (μ : Measure ℂ) (C : ℝ), IsLocallyFiniteMeasure μ ∧ SquareBound H μ C := by
  let ν := Measure.map H.symm volume
  have e (S : Set ℂ) (m : MeasurableSet S) : ν S = volume (H '' S) := by
    rw [show ν = Measure.map H.symm volume from rfl,Measure.map_apply H.symm.measurable m]
    congr 1
    ext z
    exact ⟨fun j ↦ ⟨H.symm z,j,H.apply_symm_apply _⟩,fun ⟨y,k,v⟩ ↦ by rw [← v]; simpa using k⟩
  let _ : IsFiniteMeasureOnCompacts ν := ⟨fun _ g ↦ by
    rw [e _ g.measurableSet]
    exact (g.image H.continuous).measure_lt_top⟩
  obtain ⟨A,p,u⟩ := h
  refine ⟨ν,A^2/π,inferInstance,by positivity,fun x y ↦ ?_⟩
  let r := dist (H x) (H y) / A
  have k : ball (H x) r ⊆ H '' closedBall x (dist x y) := by
    intro z m
    refine ⟨H.symm z,mem_closedBall.mpr ?_,H.apply_symm_apply _⟩
    rw [dist_comm]
    by_contra! q
    have j := u _ _ _ q.le
    rw [H.apply_symm_apply] at j
    rw [mem_ball,dist_comm] at m
    exact (lt_div_iff₀' p |>.mp m).not_ge j
  have b := measureReal_mono (μ:=volume) k
    (((isCompact_closedBall _ _).image H.continuous).measure_lt_top.ne)
  rw [Univalent.Cut.ball_area _ (by unfold r; positivity),
    measureReal_def,← e _ measurableSet_closedBall] at b
  calc
    _ = (A^2/π) * (r^2*π) := by unfold r; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

public theorem Joined.bound (h : Joined H) :
    ∃ (μ : Measure ℂ) (C : ℝ), IsLocallyFiniteMeasure μ ∧ SquareBound H μ C :=
  bound_of_triples h.triples

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
