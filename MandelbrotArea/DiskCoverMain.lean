module

public import MandelbrotArea.DiskCoverExistence
public import MandelbrotArea.DiskCoverEven

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

/-!
# A universal disk covering for domains omitting an open ball
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

public theorem Projection.cover (p : Projection U P) (o : IsOpen U) :
    IsCoveringMapOn (onDisk P) U := by
  intro z i
  obtain ⟨r,q,b⟩ := Metric.isOpen_iff.mp o z i
  have d : z ∈ ball z r := mem_ball_self q
  have := (convex_ball z r).contractibleSpace ⟨_,d⟩
  exact p.even isOpen_ball (by unfold IsSimplyConnected; infer_instance) b d

/-- A universal holomorphic covering, with the source point fixed at
zero. Both surjectivity and the covering property are included. -/
public theorem disk_cover (o : IsOpen U) (s : IsPreconnected U)
    (b : (interior Uᶜ).Nonempty) (x₀ : x ∈ U) :
    ∃ P, Projection U P ∧ P 0 = x ∧ IsCoveringMapOn (onDisk P) U := by
  obtain ⟨P,h,e⟩ := disk_projection o s b x₀
  exact ⟨P,h,e,h.cover o⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
