module

public import MandelbrotArea.RimReturnGapChronologyOmit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The projection at twice the time of a short return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma second_root (s : c ∉ attracting) (h : Shielded c n B) (b : 1 ≤ B)
    (l : j ≤ n) (e : ‖critical j c‖ ≤ C*‖critical n c‖) :
    ∃ z : ℂ, (∃ m ≤ j+1, (quad c)^[m] z = 0) ∧ ‖critical n c‖ ≤ B*‖z‖ ∧
      ‖z‖ ≤ scaleCost * (C*‖critical n c‖) := by
  obtain ⟨x,⟨m,u,v⟩,p⟩ := first_root s j
  obtain ⟨z,rfl⟩ := MandelbrotArea.Periods.Ramified.root c x
  have W := h m (u.trans l) _ v
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at W p
  have o := one_pos.trans_le b
  have k := one_pos.trans_le scale_one
  refine ⟨z,⟨m+1,by omega,by rwa [iterate_succ_apply]⟩,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact W.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ b (by norm_num : 2 ≠ 0))
      (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg k.le ((norm_nonneg _).trans e))
  rw [mul_pow]
  exact p.trans (mul_le_mul (le_self_pow₀ scale_one (by norm_num : 2 ≠ 0))
    (pow_le_pow_left₀ (norm_nonneg _) e _) (sq_nonneg _) (sq_nonneg _))

public theorem target_estimate (s : c ∉ attracting) (h : Shielded c n B) (b : 1 ≤ B) (k : 1 ≤ C)
    (l : j ≤ n) (o : 2*(j+1) ≤ m) (e : ‖critical j c‖ ≤ C*‖critical n c‖)
    (a : AnalyticOnNhd ℂ F Renorm.disk) (d : F 0 = c)
    (v : MapsTo F (ball 0 (1/2)) (punctures c R ρ m)) :
    ‖dyn c j‖ * ‖deriv F 0‖ ≤ price (C*B) * (scaleCost * (C*‖critical n c‖)) := by
  obtain ⟨z,⟨u,y,p⟩,D,L⟩ := second_root s h b l e
  let f := (quad c)^[j] ∘ F
  have H : AnalyticOnNhd ℂ f (ball (0:ℂ) (1/2)) :=
    fun _ e ↦ (iterate_entire c j _ (mem_univ _)).comp
      (a _ (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) e))
  have Y (w) (u : w ∈ ball (0:ℂ) (1/2)) : f w ≠ 0 := (v u).2 j (by omega)
  have X (w) (E : w ∈ ball (0:ℂ) (1/2)) : f w ≠ z := by
    intro r
    apply (v E).2 (u+j) (by omega)
    rw [iterate_add_apply,show (quad c)^[j] (F w) = z from r,p]
  have Z := one_pos.trans_le k
  have W := one_pos.trans_le b
  have U : 0 < ‖z‖ := pos_of_mul_pos_right
    ((norm_pos_iff.mpr (LocalSize.no_zero s n)).trans_le D) W.le
  have M : ‖f 0‖ ≤ C*B*‖z‖ := by
    rw [show f 0 = critical j c by
      rw [show f 0 = (quad c)^[j] (F 0) from rfl,d,critical_eq],mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left D Z.le)
  have V := (two H Y X U M).trans (mul_le_mul_of_nonneg_left L (price_pos (mul_pos Z W)).le)
  unfold f at V
  rw [deriv_comp _ (iterate_entire c j _ (mem_univ _)).differentiableAt
    (a _ origin).differentiableAt,d,norm_mul,(state c c j).2.deriv] at V
  exact V

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
