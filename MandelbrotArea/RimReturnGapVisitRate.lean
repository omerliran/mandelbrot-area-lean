module

public import MandelbrotArea.RimReturnGapVisitSeparate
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
# Two derivative estimates for contacts on terminal disks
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem separated (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {n i j : ℕ} {R r : ℝ} {g F : ℂ → ℂ} {v w : ℂ},
      c ∉ attracting → Shielded c n B → Hit c n i R g v → Hit c n j r F w → i < j →
      δ*‖critical n c‖^2*‖dyn c j‖ ≤ dist (critical i c) (critical j c) := by
  obtain ⟨δ,p,H⟩ := injective b
  refine ⟨δ/4,by positivity,?_⟩
  intro c n i j R r g F v w s h u z l
  have X := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have q := inverse s (by positivity) (H s h z.prior.le)
  apply le_trans _ (u.separates z l q)
  exact le_of_eq (by ring)

public theorem Hit.rate (h : Hit c n m R g v) (s : c ∉ attracting) (l : i+1 = n-m) :
    ‖critical i c‖*(1-‖v‖)^2*‖dyn c n‖ ≤ 2*R*‖dyn c i‖ := by
  have d := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have p := h.prior
  have k : g 0 = quad c (critical i c) := by
    rw [h.base,← l,critical_eq,iterate_succ_apply',critical_eq]
  have U := mem_ball_zero_iff.mp h.inside
  have V := Univalent.growth h.chart.ana h.chart.inj U
  rw [h.reaches,k,quad,norm_sub_rev,add_sub_cancel_right,norm_pow,
    le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr U))] at V
  have J := V.trans (mul_le_of_le_one_right (norm_nonneg _) U.le)
  have X := dyn_add c (i+1) m
  rw [show m+(i+1) = n by omega,(state c _ m).2.deriv] at X
  have D := h.chart.slope origin
  rw [h.base,← l,mulAt] at D
  have L : ‖dyn c n‖*‖deriv g 0‖ = R*(2*‖critical i c‖*‖dyn c i‖) := by
    rw [X,norm_mul,mul_right_comm,D,Rescaling.critical_step]
  apply le_of_mul_le_mul_left _ d
  linarith only [mul_le_mul_of_nonneg_left J (norm_nonneg (dyn c n)),L]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
