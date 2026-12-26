module

public import MandelbrotArea.RailAvoidRoot
public import MandelbrotArea.RailAvoidCount
public import MandelbrotArea.RailAvoidBottom
public import MandelbrotArea.RailAvoidPrefix
public import MandelbrotArea.RailAvoidRange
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
# Extending matching stopped paths off a finite set of punctures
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
  {Z T S : Set ℂ} {C R : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)} {A : Finset ℂ} {d : ℕ}

open Visits.Rescaling.Span

/-- Given the code and one sign per puncture in a visited disk,
the corresponding trace extends by a map of the plane missing all
punctures. The two paths need not avoid the same slits. -/
public theorem Arrival.trace_avoid (u : Arrival f p cL α a β b ω)
    (v : Arrival f p cL' α' a β' b ω')
    (k : M.Finite) (m : MatchWord M ω ω') (s : Z.Finite)
    (q : Z ⊆ ⋃ z ∈ M, D z)
    (i : U ⊆ D a) (j : V ⊆ D b) (h : RailPair U V u.path v.path)
    (n : Disjoint (railSet U V u.path v.path) Z)
    (l : HasBranches Z U C) (r : HasBranches Z V R)
    (e : railSigns (railTests Z D (reachedMarks ω b)) C R u.path =
      railSigns (railTests Z D (reachedMarks ω' b)) C R v.path) :
    Envelope.Avoid (railSet U V u.path v.path) Z := by
  rw [← m.reached b] at e
  have t := railTests_sub Z D (reachedMarks ω b)
  have test := h.tested (n.mono_right t) (l.mono t Subset.rfl) (r.mono t Subset.rfl) e
  refine roots_avoid h.compact s n ?_
  intro x hx
  obtain ⟨z,a,d⟩ := mem_iUnion₂.mp (q hx)
  by_cases y : z ∈ reachedMarks ω b
  · exact .inl (test x (mem_iUnion₂.mpr ⟨z,y,d,hx⟩))
  obtain ⟨g,w⟩ := u.omitted_root v k a y m i j h
  exact .inr ⟨D z,(f.chart z (p a)).preconnected,g,d,z,
    interior_subset (f.layer.pointed _ (p a)).interior,w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
