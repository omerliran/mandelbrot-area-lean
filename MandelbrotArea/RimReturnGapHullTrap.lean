module

public import MandelbrotArea.RimReturnGapHullDrop
public import MandelbrotArea.DistortionShift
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
# Root derivatives from a bound at one later time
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

public lemma no_disk (s : c ∉ attracting) (p : 0 < R) (i : ℕ) :
    ∃ v : ℂ, ‖v‖ < 2*R ∧ R < ‖(quad c)^[i] v‖ := by
  by_contra! e
  exact s (mem_iUnion.mpr ⟨i,disk_attracts (z:=0) p (by linarith only [p] : R < 2*R)
    (fun _ m ↦ mem_closedBall_zero_iff.mpr (e _ (mem_ball_zero_iff.mp m)))⟩)

public lemma signs (c v : ℂ) (i : ℕ) : ‖(quad c)^[i] (-v)‖ = ‖(quad c)^[i] v‖ := by
  cases i with
  | zero => exact norm_neg _
  | succ i => rw [iterate_succ_apply,iterate_succ_apply,quad,quad,neg_sq]

/-- A bound on the final iterate suffices, regardless of intervening folds. -/
public theorem all_earlier (s : c ∉ attracting) (q : 0 < d) (p : 0 < R)
    (h : ∀ y ∈ ball x d, ‖(quad c)^[n] y‖ ≤ R) (l : j ≤ n) (z : (quad c)^[j] x = 0) :
    d * ‖mulAt c x j‖ ≤ 101376 * π * R := by
  classical
  obtain ⟨v,b,e⟩ := no_disk s p (n-j)
  have L (y) (m : y ∈ ball x d) : ‖(quad c)^[n-j] ((quad c)^[j] y)‖ ≤ R := by
    rw [← iterate_add_apply,Nat.sub_add_cancel l];exact h _ m
  have V : v ≠ 0 := by
    intro E
    have J := L _ (mem_ball_self q)
    rw [z,← E] at J;exact e.not_ge J
  have P := Distortion.opposite_moving ((iterate_entire c j).mono (subset_univ _))
    q z (G:=fun _ ↦ v) analyticOnNhd_const (fun _ _ ↦ V)
    (fun y m a ↦ e.not_ge (by rw [← a];exact L _ m)) ∅
    (fun y m a ↦ False.elim (e.not_ge (by rw [← signs,← a];exact L _ m)))
  rw [(state c x j).2.deriv,Finset.card_empty,Nat.cast_zero,zero_add,mul_one] at P
  unfold mulAt
  linarith only [P,mul_le_mul_of_nonneg_left b.le Real.pi_pos.le]

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
