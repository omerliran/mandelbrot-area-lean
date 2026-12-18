module

public import MandelbrotArea.RimReturnGapCoupledBuffer
import Ray.Analytic.Log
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
# A fixed neighborhood of the contact branch avoids earlier images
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

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {X Y Z : ℂ → ℂ}

public structure Shield (c x y : ℂ) (j : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  omits : ∀ i < j, ∀ z ∈ ball x r, (quad c)^[i] z ≠ 0
  misses : ∀ i ≤ j, ∀ z ∈ ball x r, (quad c)^[i] z ≠ (quad c)^[i] y

public theorem protect (B : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ {c a : ℂ} {R D r L η : ℝ} {j k n : ℕ} {X Y : ℂ → ℂ},
    0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*B → clear c R k →
    Pull c R k X → a ∈ closedBall c r → X a = a → Pull c R k Y →
    Guided c n k L η → j ≤ k → Apart c R j Y →
    Shield c (X c) (Y c) j (σ*L^2) := by
  obtain ⟨C,q,G⟩ := noncontact B
  have z := one_pos.trans_le q
  refine ⟨1/(4*C),by positivity,?_⟩
  intro c a R D r L η j k n X Y p o l m h t v e u H J d
  have U : 0 < R := by linarith only [p,o,l]
  have V := H.pos
  have E (i) (w : i ≤ k) (Z) (A : Pull c R i Z)
      (f : ∀ t ∈ ball c R, Z t ≠ t) : Z c ∉ ball (X c) (1/(4*C)*L^2) := by
    intro b
    have I := G p o l m h t v e w A f
    have M := H.safe (w.trans_lt H.short) (A.ends _ (mem_ball_self U))
    rw [dist_comm (Z c)] at M
    rw [mem_ball,dist_comm (Z c),one_div,inv_mul_eq_div,lt_div_iff₀ (by positivity)] at b
    linarith only [I,M,b]
  refine ⟨by positivity,?_,?_⟩
  · intro i w x b F
    have W := w.trans_le J
    obtain ⟨Z,A,rfl⟩ := Punctures.extend h (mem_ball_self U) W.le F
    exact E i W.le Z A (A.ne h W) b
  intro i w x b F
  obtain ⟨Z,A,rfl,P⟩ := d.fiber w J h U u F
  exact E k le_rfl Z A P b

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
