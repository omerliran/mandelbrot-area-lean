module

public import MandelbrotArea.RescaleClusterBand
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
# An initial parameter disk reaches the outer boundary before the marks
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

public lemma split (p : 0 ≤ r) (q : r ≤ d) (t : 0 < d) (u : dist c a = d) :
    ∃ z, dist z c = d-r ∧ dist z a = r := by
  have j : 0 ≤ 1-r/d := sub_nonneg.mpr ((div_le_one t).mpr q)
  refine ⟨AffineMap.lineMap a c (r/d),?_,?_⟩
  · rw [dist_lineMap_right,Real.norm_of_nonneg j,dist_comm,u,sub_mul,
      div_mul_cancel₀ _ t.ne',one_mul]
  rw [dist_lineMap_left,Real.norm_of_nonneg (by positivity),dist_comm,u,
    div_mul_cancel₀ _ t.ne']

public lemma tangent (U : Set ℂ) (p : 0 < D) (q : 0 ≤ r) (v : r+D ≤ d)
    (u : dist c a = d) :
    (closedBall c (d-r-D) ∩ solid (island U (closedBall a r) D)).Nonempty := by
  obtain ⟨z,h,w⟩ := split q (by linarith only [p,v]) (by linarith only [p,q,v]) u
  obtain ⟨x,g,o⟩ := split p.le (by linarith only [v]) (by linarith only [p,v])
    ((dist_comm c z).trans h)
  exact ⟨x,mem_closedBall.mpr g.le,Envelope.subset _ (subset_closure
    ⟨z,Joins.start (mem_closedBall.mpr w.le),o.le⟩)⟩

public lemma fill (k : IsCompact S) (m : a ∈ S) :
    a ∈ solid (frontier (solid S)) := by
  intro f h B _ u
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (Envelope.compact k).isBounded
    h.diffContOnCl u (subset_closure (Envelope.subset S m))

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
