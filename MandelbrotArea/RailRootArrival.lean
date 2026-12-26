module

public import MandelbrotArea.RailRootMain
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
# Unvisited disks and square roots on the paired trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {a b z w : ℂ} {M N K U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {L L' : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)} {cL' : ContinuousOn L' (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}

/-- The original physical prefix, with no added caps. -/
@[expose] public def Arrival.path (u : Arrival f p cL α a β b ω) : C(I,ℂ) :=
  leafArc cL u.word.ends.1.time.1 u.lt.le u.word.ends.2.1.time.2

public theorem Arrival.omitted_disjoint (u : Arrival f p cL α a β b ω)
    (k : M.Finite) (s : z ∈ M) (n : z ∉ reachedMarks ω b) :
    Disjoint (D z) (D a) ∧ Disjoint (D z) (D b) ∧ Disjoint (D z) (range u.path) := by
  have t := u.avoids_disks k (singleton_subset_iff.mpr s) (disjoint_singleton_left.mpr n)
  obtain ⟨x,y⟩ := t.ends u.word
  refine ⟨f.layer.apart _ (p s) _ (p u.word.ends.1.mark) (Ne.symm x),
    f.layer.apart _ (p s) _ (p u.word.ends.2.1.mark) (Ne.symm y),disjoint_left.mpr ?_⟩
  rintro _ h ⟨r,rfl⟩
  exact t _ (leafTime_closed u.lt.le r) z rfl h

/-- An omitted disk is disjoint from the entire paired trace, which
carries a continuous square root relative to that disk's mark. -/
public theorem Arrival.omitted_root (u : Arrival f p cL α a β b ω)
    (v : Arrival f p cL' α' a β' b ω')
    (k : M.Finite) (s : z ∈ M) (n : z ∉ reachedMarks ω b) (m : MatchWord M ω ω')
    (i : U ⊆ D a) (j : V ⊆ D b) (h : RailPair U V u.path v.path) :
    Disjoint (D z) (railSet U V u.path v.path) ∧ RootOn z (railSet U V u.path v.path) := by
  obtain ⟨d,e,c⟩ := u.omitted_disjoint k s n
  have g := (v.omitted_disjoint k s (by rwa [← m.reached b])).2.2
  have r : Disjoint (D z) (railSet U V u.path v.path) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨d.mono_right i,e.mono_right j⟩,
      disjoint_union_right.mpr ⟨c,g⟩⟩
  have y := interior_subset (f.layer.pointed z (p s)).interior
  obtain ⟨F,l⟩ := (f.chart _ (p u.word.ends.1.mark)).branch (disjoint_left.mp d y)
  obtain ⟨G,t⟩ := (f.chart _ (p u.word.ends.2.1.mark)).branch (disjoint_left.mp e y)
  refine ⟨r,h.root (disjoint_left.mp r y) (l.mono i) (t.mono j) ?_⟩
  simpa only [positiveStep,Arrival.path,leafArc,ContinuousMap.coe_mk,leafTime_zero,leafTime_one]
    using u.step_iff v k s n m l t

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
