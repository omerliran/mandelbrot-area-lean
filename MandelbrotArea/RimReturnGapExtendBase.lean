module

public import MandelbrotArea.RimReturnGapRigidLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Common hypotheses for guided and shielded returns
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public structure Base (c : ℂ) (k : ℕ) (L : ℝ) : Prop where
  pos : 0 < L
  earlier : ∀ i ≤ k, L ≤ ‖critical i c‖
  clear : ClearDisk c k (L^2/4)

public lemma Base.of_guided (h : Guided c n k L η) : Base c k L :=
  ⟨h.pos,h.earlier,Rotor.clear h⟩

public theorem base (b : 1 ≤ B) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ {c : ℂ} {k : ℕ},
      c ∉ attracting → Shielded c k B → Base c k (α*‖critical k c‖) := by
  obtain ⟨d,p,F⟩ := ContactsAtScale.injective b
  have t := one_pos.trans_le b
  have u := one_pos.trans_le Span.scale_one
  let α := min (min 1 d) (min (1/B) (1/(B*scaleCost)))
  have a : 0 < α := by unfold α;positivity
  have v : α ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have j : α ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have g : α ≤ 1/B := (min_le_right _ _).trans (min_le_left _ _)
  have f : α ≤ 1/(B*scaleCost) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨α,a,v,?_⟩
  intro c k s h
  have D := norm_pos_iff.mpr (LocalSize.no_zero s k)
  have P : (α*‖critical k c‖)^2/4 ≤ α*‖critical k c‖^2 := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (show α^2 ≤ α by nlinarith only [v,a]) (sq_nonneg ‖critical k c‖),
      show 0 ≤ α*‖critical k c‖^2 by positivity]
  refine ⟨mul_pos a D,?_,by positivity,(F s h le_rfl).mono
    (ball_subset_ball (P.trans (mul_le_mul_of_nonneg_right j (sq_nonneg _)))),?_⟩
  · intro i l
    have V := (PhaseHull.standard s b h).floor s l
    rw [Real.sqrt_sq (norm_nonneg _)] at V
    apply (mul_le_mul_of_nonneg_right f (norm_nonneg _)).trans
    apply le_trans _ V
    exact le_of_eq (by field_simp)
  intro i l z e Z
  have Q := (mem_ball.mp e).trans_le (P.trans (mul_le_mul_of_nonneg_right g (sq_nonneg _)))
  rw [one_div,lt_inv_mul_iff₀ t] at Q
  exact Q.not_ge (h _ l _ Z)

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
