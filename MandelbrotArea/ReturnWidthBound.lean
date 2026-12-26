module

public import MandelbrotArea.ReturnWidthRoot
public import MandelbrotArea.ReturnWidthNear
public import MandelbrotArea.ReturnWidthStep
public import MandelbrotArea.ReturnWidthSeparate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Period comparison in the two cases of a quadratic preimage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx Jdx : Type} {S : Layout Idx} {T : Layout Jdx} {K J U V : Set ℂ}
  {i : Idx} {j : Jdx} {x y z c : ℂ} {f g : ℂ → ℂ} {h p : ℝ}

/-- A full preimage consisting of just the indicated disk costs
at most two turns. -/
public theorem branched_width (m : MapsTo (quad c) S.regionᶜ T.regionᶜ)
    (w : c ∉ T.region) (e : quad c '' S.island i = T.island j)
    (u : quad c ⁻¹' T.island j = S.island i) :
    S.width i ≤ 2*T.width j := by
  obtain ⟨g,d⟩ := rootStrip j m w
  have h : Neg.neg ⁻¹' S.island i ⊆ S.island i := by
    intro z v
    rw [← u] at v ⊢
    simpa only [mem_preimage,quad,neg_sq] using v
  have a := d.approaches e
  rw [union_eq_self_of_subset_right h] at a
  have p (z : ℂ) (v : z ∈ band 1) : g (z+((2*T.width j:ℝ):ℂ)) = g z := by
    rw [two_mul,Complex.ofReal_add,← add_assoc]
    have y := (band_shift _ (T.width j) _).mpr v
    rcases d.step w with s|s
    · rw [s _ y,s _ v]
    rw [s _ y,s _ v,neg_neg]
  simpa only [one_mul] using a.width zero_lt_one d.reg d.into
    (mul_pos zero_lt_two (T.width_pos j)) p

/-- A disk disjoint from its negative selects a single sign of the
root on a low band. One target turn then suffices everywhere. -/
public theorem unbranched_width (m : MapsTo (quad c) S.regionᶜ T.regionᶜ)
    (w : c ∉ T.region) (e : quad c '' S.island i = T.island j)
    (u : Disjoint (S.island i) (Neg.neg ⁻¹' S.island i)) :
    S.width i ≤ T.width j := by
  obtain ⟨g,d⟩ := rootStrip j m w
  have k := (S.closedChart i).compact
  have ex : ∃ l, RootStrip S T c j l ∧ Approaches l (S.island i) := by
    rcases (d.approaches e).sign k u zero_lt_one d.reg.continuousOn with a|a
    · exact ⟨g,d,a⟩
    exact ⟨_,d.neg m,a⟩
  obtain ⟨l,b,a⟩ := ex
  have y := (b.step w).resolve_right (a.no_negative zero_lt_one k u)
  simpa only [one_mul] using a.width zero_lt_one b.reg b.into (T.width_pos j) y

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
