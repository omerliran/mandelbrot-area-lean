module

public import MandelbrotArea.RimReturnGapTimeAll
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
# Lower bounds on the distance between a critical image and a precritical point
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem avoid (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c y : ℂ} {n i k : ℕ},
      c ∉ attracting → Shielded c n B → k+i ≤ n → (quad c)^[k] y = 0 →
      δ*‖critical n c‖^2*‖dyn c i‖ ≤ dist (critical i c) y := by
  have B₀ := one_pos.trans_le b
  obtain ⟨L,l,H⟩ := ContactsAtScale.injective b
  let d := min L (1/B)
  have p : 0 < d := by unfold d; positivity
  refine ⟨d/4,by positivity,?_⟩
  intro c y n i k s h r v
  by_contra! e
  have U := (H s h (show i ≤ n by omega)).mono (ball_subset_ball
    (mul_le_mul_of_nonneg_right (min_le_left L (1/B)) (sq_nonneg _)))
  have W : y ∈ ball ((quad c)^[i] c) (d*‖critical n c‖^2*‖deriv ((quad c)^[i]) c‖/4) := by
    rw [mem_ball,dist_comm,← critical_eq,(state c c i).2.deriv]
    change _ < d*‖critical n c‖^2*‖dyn c i‖/4
    linarith only [e]
  obtain ⟨x,X,rfl⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _)) U W
  rw [← iterate_add_apply] at v
  have Z := h (k+i) r x v
  have J := (mem_ball.mp X).trans_le
    (mul_le_mul_of_nonneg_right (min_le_right L (1/B)) (sq_nonneg _))
  rw [one_div,lt_inv_mul_iff₀ B₀] at J
  exact J.not_ge Z

public lemma fixed_floor (s : c ∉ attracting) (p : 0 < m)
    (u : ¬Early c n m (16*T)) (l : i ≤ n) (x : ‖critical i c‖ ≤ T*‖critical n c‖) :
    1 ≤ 4096*(m:ℝ)^3*‖dyn c (i+1)‖ :=
  le_of_not_gt fun e ↦ u (low s l x p e)

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
