module

public import MandelbrotArea.SweepFrameArc
public import MandelbrotArea.SweepFrameHalves
public import MandelbrotArea.SweepFramePush
public import MandelbrotArea.SweepFrameCompact
public import MandelbrotArea.SweepFrameSides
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
# Two sides at every unmarked point of a central path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Λ : Type} {M K : Set ℂ} {b u t v r : I} {z : ℂ}
  {l k : Λ} {J : ℂ → ℂ}

variable (W : Sweep Λ M)

public theorem Sweep.sides (q : b ∈ Ioo (0 : I) 1)
    (z : ℂ) (h : z ∈ W.trace b) (a : z ∉ M) :
    ∃ V ∈ 𝓝 z, ∃ A B : Set ℂ, A ⊆ (W.trace b)ᶜ ∧ B ⊆ (W.trace b)ᶜ ∧
      IsPreconnected A ∧ IsPreconnected B ∧ V \ W.trace b ⊆ A ∪ B ∧
      V ∩ W.trace b ⊆ closure A ∩ closure B := by
  obtain ⟨l,t,s,rfl⟩ := W.trace_cases h a
  refine ⟨_,seam_neighborhood (W.cont l) (W.single l) q s,
    _,_,W.off l b (Ioo 0 b) (fun y => lt_irrefl _ y.2),
    W.off l b (Ioo b 1) (fun y => lt_irrefl _ y.1),
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (W.cont l).continuousOn,
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (W.cont l).continuousOn,
    W.cover l b,?_⟩
  intro y hy
  obtain ⟨r,g,rfl⟩ := W.inside l b hy
  exact W.both l q g

/-- The only extra local data needed at the marks are radial charts. -/
public theorem Sweep.framed [Finite Λ] (q : b ∈ Ioo (0 : I) 1)
    (h : IsCompact M) (r : ∀ z ∈ M, RadialAt (W.trace b) z) :
    Framed M (W.trace b) :=
  ⟨W.compact h b,W.arcs b,W.sides q,r⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
