module

public import MandelbrotArea.PhysicalRoomBasic
import MandelbrotArea.ReturnFrameDisk
import MandelbrotArea.TargetChart
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conformal radii from physical disk bounds

Apply Schwarz to the inverse chart at its center and Cauchy's estimate
to the chart on an interior circle. Applying the bounds in physical
coordinates yields the same scale factor for both normalized radii.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {d₀ α C R a₀ : ℝ}

/-- A ball about the marked center bounds the conformal radius from
below, and a ball about the origin bounds it from above. -/
public lemma chart_radii (h : DiskMap f W) (q : 0 < r) (p : 0 < R)
    (i : ball (f 0) r ⊆ W) (o : W ⊆ ball (0:ℂ) R) :
    r/2 ≤ ‖deriv f 0‖ ∧ ‖deriv f 0‖ ≤ 2*R := by
  constructor
  · let g := invFunOn f disk
    have zero : g (f 0) = 0 := h.bij.invOn_invFunOn.1 Charts.center_mem
    have maps : MapsTo g (ball (f 0) r) (closedBall (g (f 0)) 1) := by
      rw [zero]
      exact fun _ z ↦ ball_subset_closedBall (invFunOn_pos (h.bij.surjOn (i z))).1
    have b := Complex.norm_deriv_le_div_of_mapsTo_ball
      (h.inverse.differentiableOn.mono i) maps q
    have eq : g ∘ f =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
      exact h.bij.invOn_invFunOn.1 hz
    have a := eq.deriv_eq
    rw [deriv_comp _ (h.inverse _ (h.bij.mapsTo Charts.center_mem)).differentiableAt
      (h.analytic _ Charts.center_mem).differentiableAt,deriv_id'] at a
    have t := mul_le_mul_of_nonneg_right b (norm_nonneg (deriv f 0))
    rw [← norm_mul,a,norm_one,div_mul_eq_mul_div,one_mul] at t
    linarith [(le_div_iff₀ q).mp t]
  have sub : closedBall (0:ℂ) (2/3) ⊆ disk := closedBall_subset_ball (by norm_num)
  have d := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 2/3)
    (h.analytic.differentiableOn.diffContOnCl_ball sub)
    (fun _ z ↦ (mem_ball_zero_iff.mp (o (h.bij.mapsTo (sub (sphere_subset_closedBall z))))).le)
  linarith

/-- The physical source and target radii rescale by the same factor. -/
public theorem Frame.bounds (h : Frame m x ψ φ) (u : physical m x '' (ψ '' disk) = U)
    (v : physical m x '' (φ '' disk) = V) (p : 0 < r) (q : 0 < R)
    (a : ball (0:ℂ) r ⊆ U) (t : ball ((quad x)^[m+1] 0) r ⊆ V) (s : V ⊆ ball (0:ℂ) R)
    (i : U ⊆ V) :
    r/2*‖dyn x m‖ ≤ ‖deriv ψ 0‖ ∧ ‖deriv ψ 0‖ ≤ 2*R*‖dyn x m‖ ∧
    r/2*‖dyn x m‖ ≤ ‖deriv φ 0‖ ∧ ‖deriv φ 0‖ ≤ 2*R*‖dyn x m‖ := by
  have pos := norm_pos_iff.mpr h.ne
  have estimate (f : ℂ → ℂ) (W : Set ℂ) (d : DiskMap f (f '' disk))
      (e : physical m x '' (f '' disk) = W) (l : ball ((physical m x ∘ f) 0) r ⊆ W)
      (w : W ⊆ ball (0:ℂ) R) :
      r/2*‖dyn x m‖ ≤ ‖deriv f 0‖ ∧ ‖deriv f 0‖ ≤ 2*R*‖dyn x m‖ := by
    have g := physical_map d h.ne
    rw [e] at g
    have z := chart_radii g p q l w
    simp only [comp_def,physical,deriv_div_const,norm_div] at z
    exact ⟨(le_div_iff₀ pos).mp z.1,(div_le_iff₀ pos).mp z.2⟩
  have src := estimate ψ U h.source u (by simpa [physical,h.zero] using a) (i.trans s)
  refine ⟨src.1,src.2,estimate φ V h.target v ?_ s⟩
  rw [comp_apply,h.first,mark_one,physical,mul_div_cancel_left₀ _ h.ne,← zero_start]
  exact t

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
