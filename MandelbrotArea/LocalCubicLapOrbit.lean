module

public import MandelbrotArea.LocalCubicLapShield
public import MandelbrotArea.OmittedGrowth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Comparability of the critical orbit at every phase
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

public lemma values (a : Pull c p n U V φ ψ w) (u : w ≠ 0) (i : ℕ) :
    ‖critical i c‖ ≤ Univalent.stretch ‖w‖ * ‖(quad c)^[i+1] p‖ ∧
    ‖(quad c)^[i+1] p‖ ≤ Univalent.stretch ‖w‖ * ‖critical i c‖ := by
  obtain ⟨g,b,e,t,h⟩ := chart a u
  have d (m : ℕ) : Univalent.Sheet ((quad c)^[m] ∘ g) :=
    ⟨fun _ l ↦ (iterate_entire _ _ _ (mem_univ _)).comp (b _ l),h _⟩
  have r : 0 ∉ ((quad c)^[i] ∘ g) '' ball 0 1 := by
    rintro ⟨z,l,q⟩
    have y := (d (i+1)).inj.deriv_ne_zero isOpen_ball l ((d (i+1)).ana _ l)
    have v : (quad c)^[i+1] ∘ g = quad c ∘ ((quad c)^[i] ∘ g) := by
      rw [iterate_succ',comp_assoc]
    rw [v,deriv_comp _ (quad_deriv _ _).differentiableAt
      ((d i).ana _ l).differentiableAt,q,(quad_deriv _ _).deriv,mul_zero,zero_mul] at y
    exact y rfl
  have l := mem_ball_zero_iff.mp a.inside
  simpa only [comp_apply,t,e,dist_zero_right,iterate_succ_apply,critical_eq] using
    And.intro ((d i).outside r l) ((d i).opposite r l)

public lemma same_value (a : Phase c p n) (i k : ℕ) :
    (quad c)^[i+k*(n+1)+1] p = (quad c)^[i+1] p := by
  rw [show i+k*(n+1)+1 = i+1+(n+1)*k by rw [Nat.mul_comm k]; omega,
    iterate_add_apply,Surgery.Capture.fixed a]

public lemma pull_value (a : Pull c p n U V φ ψ w)
    (b : w ≠ 0) {i j : ℕ} (e : (quad c)^[i+1] p = (quad c)^[j+1] p) :
    (1-‖w‖)^4 * ‖critical i c‖ ≤ (1+‖w‖)^4 * ‖critical j c‖ := by
  have u := (values a b i).1
  rw [e] at u
  have r := u.trans (mul_le_mul_of_nonneg_left (values a b j).2
    (Univalent.stretch_pos (norm_nonneg w) (mem_ball_zero_iff.mp a.inside)).le)
  rw [← mul_assoc,← sq,Univalent.stretch,← pow_mul,div_pow,div_mul_eq_mul_div,
    le_div_iff₀' (pow_pos (sub_pos.mpr (mem_ball_zero_iff.mp a.inside)) _)] at r
  exact r

public theorem orbit (a : Phase c p n)
    (e : (quad c)^[i+1] p = (quad c)^[j+1] p) :
    (1-‖mulAt c p (n+1)‖)^2 * ‖critical i c‖ ≤
      (1+‖mulAt c p (n+1)‖)^2 * ‖critical j c‖ := by
  rcases (norm_nonneg (mulAt c p (n+1))).eq_or_lt with b|b
  · obtain ⟨U,V,φ,ψ,w,h,d⟩ := a.small
    have l : w = 0 := norm_le_zero_iff.mp (d.trans b.ge)
    have v : p = 0 := h.src.symm.trans (l ▸ h.center)
    rw [v,zero_start,zero_start] at e
    simp [← b,e]
  exact passage a b (norm_nonneg _) (norm_nonneg _)
    (fun t y ↦ pull_value t y e)

/-- The comparison includes arbitrary laps and uses only a
single power of the squared distortion ratio. -/
public theorem orbit_laps (a : Phase c p n) (i k l : ℕ) :
    (1-‖mulAt c p (n+1)‖)^2 * ‖critical (i+k*(n+1)) c‖ ≤
      (1+‖mulAt c p (n+1)‖)^2 * ‖critical (i+l*(n+1)) c‖ :=
  orbit a ((same_value a i k).trans (same_value a i l).symm)

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
