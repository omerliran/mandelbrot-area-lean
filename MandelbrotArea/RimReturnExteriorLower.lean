module

public import MandelbrotArea.RimReturnExteriorUpper
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Control of the analytic part from the mass of the large annulus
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

public lemma situated (p : 8 ≤ R) (d : ‖x‖ = R/2) :
    closedBall x (4*(R/32)) ⊆ QuadTransfer.Bands.zone 1 R := by
  intro z m
  have b := mem_closedBall.mp m
  rw [dist_eq_norm] at b
  have j := norm_sub_norm_le x z
  rw [norm_sub_rev] at j
  exact ⟨by linarith only [d,p,b,j], by linarith only [d,p,b,norm_sub_norm_le z x]⟩

public lemma sphere_bound (p : 8 ≤ R) (h : Test.View u 0 F ℋ a v T)
    (d : R < T) (b : ‖a‖ ≤ 2) (e : ‖v‖ ≤ 2) (m : ‖x‖ = R/2) :
    R^2*‖ℋ x‖ ≤ 1024*annular (field a v ℋ) R + 6*R^2 := by
  have y := submean (by linarith only [p] : 0 < R/32) (situated p m)
    (analytic h d.le) (integrable h d)
  have j : ‖ℋ x‖ ≤ ‖field a v ℋ x‖ + 6 := by
    have v := norm_sub_le (field a v ℋ x) (2*a/x^2+v/x)
    rw [field,add_sub_cancel_left] at v
    exact v.trans (add_le_add_right (poles b e (by linarith only [m,p])) _)
  unfold annular
  linarith only [y,mul_le_mul_of_nonneg_left j (sq_nonneg R)]

public lemma lower (p : 8 ≤ R) (h : Test.View u 0 F ℋ a v T) (d : R < T)
    (b : ‖a‖ ≤ 2) (e : ‖v‖ ≤ 2) (m : x ∈ ball (0:ℂ) (R/2)) :
    R^2*‖ℋ x‖ ≤ 1024*annular (field a v ℋ) R + 6*R^2 := by
  have t : 0 < R/2 := by linarith only [p]
  have j : AnalyticOnNhd ℂ ℋ (closure (ball 0 (R/2))) := by
    rw [closure_ball _ t.ne']
    exact h.analytic.mono (closedBall_subset_ball (by linarith only [p,d]))
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < R^2)]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    j.differentiableOn.diffContOnCl ?_ (subset_closure m)
  intro z hz
  rw [frontier_ball _ t.ne',mem_sphere,dist_zero_right] at hz
  rw [le_div_iff₀ (by positivity : 0 < R^2),mul_comm]
  exact sphere_bound p h d b e hz

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
