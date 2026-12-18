module

public import MandelbrotArea.RimReturnGapHullTrap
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
# A Harnack estimate using only the last generation of precritical points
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
namespace PhaseHull
open Rescaling Rescaling.Span Rescaling.Growth Preimages PhaseTube Envelope
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Last (c : ℂ) (n : ℕ) (r T η : ℝ) (S : Set ℂ) : Prop where
  base : c ∈ S
  conn : IsPreconnected S
  size : S ⊆ closedBall c (T*r^2)
  clear : ∀ z ∈ S, ∀ y, (quad c)^[n] y = 0 → η*r^2 ≤ dist z y

public theorem last (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ} {S : Set ℂ},
      c ∉ attracting → Shielded c n B → r = ‖critical n c‖ →
      Last c n r T η S → ∀ x ∈ S, ‖(quad c)^[n] x‖ ≤ C*r := by
  have X := one_pos.trans_le b
  have Z := one_pos.trans_le t
  have Y := one_pos.trans_le Span.scale_one
  let J := 32*(B*scaleCost)
  let V := (η/2)/(T+1)/J
  have J₀ : 0 < J := by unfold J;positivity
  have V₀ : 0 < V := by unfold V;positivity
  obtain ⟨C,o,G⟩ := transfer T (show 0 < η/8 by positivity)
    (show 0 < 2/V by positivity) 1
  refine ⟨C,o,?_⟩
  rintro c n _ S s h rfl g x m
  let r := ‖critical n c‖
  have p : 0 < r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have Q := sq_pos_of_pos p
  apply G p g.conn g.base m g.size (iterate_entire c n) _ (by rw [← critical_eq,one_mul])
  intro z w y e
  have W : dist y z ≤ η/2*r^2 := by
    linarith only [mem_ball.mp e,mul_pos q Q]
  have P : ∀ i ≤ n, 32*(r/J) ≤ ‖critical i c‖ := by
    intro j j'
    have F := (standard s b h).floor s j'
    rwa [Real.sqrt_sq (norm_nonneg _)] at F
  have H : V*r ≤ ‖(quad c)^[n] y‖ := by
    rcases le_or_gt (r/J) ‖(quad c)^[n] y‖ with a|a
    · apply le_trans _ a
      rw [show V*r = (η/2)/(T+1)*(r/J) by unfold V;ring]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
        (by linarith only [t,u]))
    obtain ⟨v,k,A⟩ := accurate_zero (by positivity) rfl a P
    have M : η/2*r^2 ≤ dist v y := by
      linarith only [g.clear _ w v k,W,dist_triangle_left z v y,dist_comm y z,dist_comm y v]
    have N : dist y c ≤ (T+1)*r^2 := by
      linarith only [mem_closedBall.mp (g.size w),W,dist_triangle y z c,
        mul_le_mul_of_nonneg_right u Q.le,Q]
    have E := (mul_le_mul_of_nonneg_left M (show 0 ≤ r/J by positivity)).trans
      (A.trans (mul_le_mul_of_nonneg_left N (norm_nonneg _)))
    unfold V
    field_simp at E ⊢
    linarith only [E]
  rw [div_mul_eq_mul_div,lt_div_iff₀ V₀]
  linarith only [H,mul_pos V₀ p]

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
