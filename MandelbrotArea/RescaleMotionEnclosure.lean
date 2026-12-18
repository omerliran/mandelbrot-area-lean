module

public import MandelbrotArea.RescaleMotionSolid
public import MandelbrotArea.PerturbPost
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
# Uniform stability of interior parameters under entire deformations
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Motion
variable {S D : Set ℂ}

open Perturbation
variable {J : ℂ → ℂ × ℂ → ℂ} {e : ℂ}

public lemma close (a : Atlas J) (l : ‖e‖ < 1) (h : x ∈ closure attracting) :
    ‖a.trace x e - x‖ ≤ 8 * ‖e‖ := by
  have b : MapsTo (a.trace x) (ball 0 1) (closedBall (a.trace x 0) 8) := by
    intro z v
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [a.trace_size (mem_ball_zero_iff.mp v) h,
        a.trace_size (by norm_num : ‖(0:ℂ)‖ < 1) h])
  have p := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (a.trace_spec h).1.differentiableOn b (mem_ball_zero_iff.mpr l)
  rwa [(a.trace_spec h).2.1,dist_zero_right,dist_eq_norm,div_one] at p

public lemma continuous (a : Atlas J) (l : ‖e‖ < 1) :
    ContinuousOn (fun x ↦ a.trace x e) (closure attracting) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_subtype_val.comp (a.transport l).continuous).congr
  intro x
  exact (a.trace_eq l (a.transport_spec l x)).symm

public theorem bounded (a : Atlas J) (p : 0 < ‖e‖) (l : ‖e‖ < 1)
    (h : closedBall y (16*‖e‖) ⊆ MandelbrotArea.M)
    (t : Differentiable ℂ (fun x ↦ Perturbation.track (J e) x i)) :
    ‖Perturbation.track (J e) y i‖ ≤ 4 := by
  have k : IsCompact MandelbrotArea.M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  have s : frontier MandelbrotArea.M ⊆ closure attracting := boundary_approximated
  have j := encloses k ((continuous a l).mono s) (by positivity : 0 < 8*‖e‖)
    (fun x v ↦ close a l (s v)) (y:=y) (by rw [← mul_assoc]; norm_num; exact h)
  apply j _ t 4 (by norm_num)
  rintro _ ⟨x,v,rfl⟩
  exact a.post_size (s v) i l

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
