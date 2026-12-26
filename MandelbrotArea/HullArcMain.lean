module

public import MandelbrotArea.HullArcConnect
public import MandelbrotArea.HullArcIntersection
public import MandelbrotArea.HullArcLocal
public import MandelbrotArea.HullArcTrim
public import MandelbrotArea.HullArcPair
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Every free point on an attached arc is approached by newly enclosed points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Visits.Rescaling.Span
variable {A B K H D U V W : Set ℂ} {x y z : ℂ} {a b α β s : ℝ} {L : ℝ → ℂ}

/-- If the middle piece is separated from the newly filled region,
its intersection with the remainder has to be preconnected. -/
public theorem filled_inter (c : IsCompact A) (b : IsPreconnected A)
    (k : IsCompact W) (w : IsPreconnected W) (e : A ∪ W = K)
    (d : Disjoint A (closure (addedRegion K))) : IsPreconnected (A ∩ W) := by
  have n : IsCompact K := e ▸ c.union k
  have m := add_closure n
  have j : IsCompact (closure (addedRegion K)) :=
    (Envelope.compact n).of_isClosed_subset isClosed_closure (by rw [← m]; exact subset_union_right)
  have full : A ∪ (W ∪ closure (addedRegion K)) = Envelope.solid K := by
    rw [← union_assoc,e,m]
  rw [← omit_closure d W]
  exact Envelope.inter c b (k.union j) (trimmed_connected n k w e d)
    (by rw [full]; exact solid_full _)

/-- A simple arc with both ends attached to a compact connected set
has newly enclosed points arbitrarily close to each free interior
point. No regularity or simplicity of the rest of the trace is used. -/
public theorem filled_near_arc (k : IsCompact D) (b₀ : IsPreconnected D)
    (u : L a ∈ D) (v : L b ∈ D)
    (c : ContinuousOn L (Icc a b)) (i : InjOn L (Icc a b))
    (t : s ∈ Ioo a b) (n : L s ∉ D) :
    L s ∈ closure (addedRegion (D ∪ L '' Icc a b)) := by
  by_contra h
  obtain ⟨α,β,l,p,q,r,m⟩ := aroundArc_local c t
    (k.isClosed.isOpen_compl.inter isClosed_closure.isOpen_compl) ⟨n,h⟩
  have j := p.trans q
  have d := c.mono (Icc_subset_Icc l r)
  have e := filled_inter (isCompact_Icc.image_of_continuousOn d)
    (isPreconnected_Icc.image _ d) (aroundArc_compact k c l j.le r)
    (aroundArc_connected b₀ u v c l j.le r) (aroundArc_union D L l j.le r)
    (disjoint_left.mpr (fun _ a => (m a).2))
  rw [aroundArc_inter i l j.le r (disjoint_left.mpr (fun _ a => (m a).1))] at e
  exact j.ne (i ⟨l,j.le.trans r⟩ ⟨l.trans j.le,r⟩ (two_tips e))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
