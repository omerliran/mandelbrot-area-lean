module

public import MandelbrotArea.RescaleClusterCross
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# When a cluster encloses the base point it contains the entire initial disk in its hull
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

namespace ClusterPath
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S V W : Set ℂ}

public lemma trap (u : dist c a = d)
    (h : ∀ z ∈ U, d-r ≤ dist z c) (e : c ∈ solid (island U (closedBall a r) D)) :
    ball c (d-r-D) ⊆ solid (island U (closedBall a r) D) := by
  have l : island U (closedBall a r) D ⊆ {z | d-r-D ≤ dist z c} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_id.dist continuous_const))
    rintro z ⟨y,m,i⟩
    have o : d-r ≤ dist y c := by
      cases m with
      | start w => linarith only [mem_closedBall.mp w,dist_triangle c y a,dist_comm c y,u]
      | next _ k _ => exact h _ k
    change d-r-D ≤ dist z c
    linarith only [dist_triangle y z c,dist_comm z y,o,i]
  intro z t
  by_contra b
  have g := mem_ball.mp t
  obtain ⟨w,i,j⟩ := attach Metric.isPreconnected_ball t b
    ⟨c,mem_ball_self (dist_nonneg.trans_lt g),e⟩
  exact (mem_ball.mp i).not_ge (l (Envelope.rim isClosed_closure j))

public lemma opposite (p : 0 < d) (t : 0 ≤ R) (u : dist c a = d) :
    ∃ z, dist z c = R ∧ dist z a = d+R := by
  have v : 0 ≤ (d+R)/d := by positivity
  have j : 1-(d+R)/d = -(R/d) := by field_simp;ring
  refine ⟨AffineMap.lineMap a c ((d+R)/d),?_,?_⟩
  · rw [dist_lineMap_right,j,norm_neg,Real.norm_of_nonneg (by positivity),dist_comm,u,
      div_mul_cancel₀ _ p.ne']
  rw [dist_lineMap_left,Real.norm_of_nonneg v,dist_comm,u,
    div_mul_cancel₀ _ p.ne']

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
