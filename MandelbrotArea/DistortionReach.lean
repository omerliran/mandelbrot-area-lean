module

public import MandelbrotArea.DistortionLower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Crossing radii by lifting straight lines through the chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

/-- The lifted straight line, parametrized from the origin to the preimage
of the marked endpoint and continued beyond it. -/
@[expose] public def line (h : ℂ ≃ₜ ℂ) (z : ℂ) (t : ℝ) :=
  h.symm (h 0 + t • (h z - h 0))

public lemma line_zero (h : ℂ ≃ₜ ℂ) (z : ℂ) : line h z 0 = 0 := by simp [line]

public lemma line_one (h : ℂ ≃ₜ ℂ) (z : ℂ) : line h z 1 = z := by simp [line]

public lemma line_distance (h : ℂ ≃ₜ ℂ) (z : ℂ) (ht : 0 ≤ t) :
    dist (h 0) (h (line h z t)) = t * dist (h 0) (h z) := by
  rw [line,h.apply_symm_apply,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht,dist_comm,dist_eq_norm]

public lemma line_ivt (h : ℂ ≃ₜ ℂ) (z : ℂ) (pq : p ≤ q)
    (l : ‖line h z p‖ ≤ s) (u : s ≤ ‖line h z q‖) :
    ∃ w, ‖w‖ = s ∧ ∃ t ∈ Icc p q, w = line h z t := by
  have c : Continuous (fun t ↦ ‖line h z t‖) :=
    (h.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
  obtain ⟨t,m,e⟩ := intermediate_value_Icc pq c.continuousOn (show s ∈ Icc _ _ from ⟨l,u⟩)
  exact ⟨_,e,t,m,rfl⟩

/-- The inradius is attained, and every smaller centred circle in the
source has a point at or below this physical radius. -/
public theorem reach (h : ℂ ≃ₜ ℂ) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ball (h 0) b ⊆ h '' ball 0 r ∧
      ∀ s ∈ Icc 0 r, ∃ w : ℂ, ‖w‖ = s ∧ dist (h 0) (h w) ≤ b := by
  have ne : (sphere (0:ℂ) r).Nonempty := ⟨_,circleMap_mem_sphere 0 hr.le 0⟩
  obtain ⟨z,hz,low⟩ := (isCompact_sphere _ _).exists_isMinOn ne
    (continuous_const.dist h.continuous).continuousOn (f := fun z ↦ dist (h 0) (h z))
  have zr : ‖z‖ = r := by simpa [mem_sphere] using hz
  have nz : 0 ≠ z := by rintro rfl; simp at zr; linarith
  refine ⟨dist (h 0) (h z),dist_pos.mpr (h.injective.ne nz),?_,?_⟩
  · intro w hw
    refine ⟨h.symm w,mem_ball_zero_iff.mpr ?_,h.apply_symm_apply _⟩
    by_contra! e
    obtain ⟨y,hy,t,m,rfl⟩ := line_ivt (s := r) h (h.symm w) zero_le_one
      (by rw [line_zero,norm_zero]; exact hr.le) (by rw [line_one];exact e)
    have l := low (show line h (h.symm w) t ∈ sphere (0:ℂ) r by simpa [mem_sphere] using hy)
    change dist (h 0) (h z) ≤ dist (h 0) (h (line h (h.symm w) t)) at l
    rw [line_distance h _ m.1,h.apply_symm_apply] at l
    have e' := l.trans (mul_le_of_le_one_left dist_nonneg m.2)
    exact (mem_ball.mp hw).not_ge (e'.trans_eq (dist_comm ..))
  · intro s hs
    obtain ⟨y,hy,t,m,rfl⟩ := line_ivt (s := s) h z zero_le_one
      (by rw [line_zero,norm_zero];exact hs.1) (by rw [line_one,zr];exact hs.2)
    exact ⟨_,hy,(line_distance h z m.1).le.trans (mul_le_of_le_one_left dist_nonneg m.2)⟩

/-- Continue the lifted line beyond the marked point. Compactness of
the image of the closed radius-four disk forces an exit. -/
public theorem beyond (h : ℂ ≃ₜ ℂ) (hx : ‖x‖ ≤ 2)
    (hd : 0 < dist (h 0) (h x)) (hs : s ∈ Icc (2:ℝ) 4) :
    ∃ w : ℂ, ‖w‖ = s ∧ dist (h 0) (h x) ≤ dist (h 0) (h w) := by
  have ne : (closedBall (0:ℂ) 4).Nonempty := ⟨0,mem_closedBall_self (by norm_num)⟩
  obtain ⟨z,_,high⟩ := (isCompact_closedBall _ _).exists_isMaxOn ne
    (continuous_const.dist h.continuous).continuousOn (f := fun z ↦ dist (h 0) (h z))
  let q := dist (h 0) (h z) / dist (h 0) (h x) + 1
  have u : 1 ≤ q := le_add_of_nonneg_left (div_nonneg dist_nonneg hd.le)
  have out : s ≤ ‖line h x q‖ := by
    by_contra! k
    have l := high (show line h x q ∈ closedBall 0 4 from
      mem_closedBall_zero_iff.mpr (k.le.trans hs.2))
    change dist (h 0) (h (line h x q)) ≤ dist (h 0) (h z) at l
    rw [line_distance h x (zero_le_one.trans u)] at l
    unfold q at l
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at l
    linarith
  obtain ⟨w,hw,t,m,rfl⟩ := line_ivt (s := s) h x u (by rw [line_one];exact hx.trans hs.1) out
  exact ⟨_,hw,(le_mul_of_one_le_left dist_nonneg m.1).trans_eq
    (line_distance h x (zero_le_one.trans m.1)).symm⟩

public theorem Regular.lower (H : Regular h r κ) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ‖x‖ ≤ 2) (hb : 0 < b) (bd : b ≤ dist (h 0) (h x))
    (small : ∀ s ∈ Icc 0 r, ∃ w : ℂ, ‖w‖ = s ∧ dist (h 0) (h w) ≤ b) :
    r * Real.log (dist (h 0) (h x)/b) ≤
      (1 + 1/π) * ∫ z in band r, density h (h 0) b (dist (h 0) (h x)) z := by
  rw [Real.log_div (hb.trans_le bd).ne' hb.ne']
  apply (H.slices hr (h 0) hb bd).lower hr hr' (density_nonneg h _ _ _)
  · intro s hs
    obtain ⟨w,hw,kw⟩ := small s ⟨((half_pos hr).trans hs.1).le,hs.2.le⟩
    obtain ⟨u,hu,eu⟩ := arg_circle hw
    exact ⟨u,hu,by rw [value,eu,potential_low bd kw]⟩
  · intro s hs
    obtain ⟨w,hw,kw⟩ := beyond h hx (hb.trans_le bd) (Ioo_subset_Icc_self hs)
    obtain ⟨u,hu,eu⟩ := arg_circle hw
    exact ⟨u,hu,by rw [value,eu,potential_high kw]⟩

end
end MandelbrotArea.Periods.Distortion
