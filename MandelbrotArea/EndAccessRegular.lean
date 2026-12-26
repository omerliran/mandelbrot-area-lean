module

public import MandelbrotArea.EndAccessSmooth
public import MandelbrotArea.EndAccessMeet
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind

/-!
# Local regular parametrization through either physical rim
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}
  {P C H : ℂ → ℂ} {R ε : ℝ} {Z : Set ℂ} {L₀ R₀ : ℂ}

namespace Passage

public theorem continuation (m : z ∈ E.withRims) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧
      f =ᶠ[𝓝[fullBand] z] E.start.chart := by
  by_cases a : z ∈ band 1
  · exact ⟨E.start.chart,E.start.reg _ a,E.start.orient.project_simple S.cover S.domain a,
      EventuallyEq.rfl⟩
  obtain ⟨_,h⟩ := on_arc m a
  obtain ⟨f,r,d,l⟩ := Side.extension_closed h
  have k := E.start.lift_reg m.1
  refine ⟨f ∘ E.start.lift,r.comp k,?_,?_⟩
  · rw [deriv_comp z r.differentiableAt k.differentiableAt]
    exact mul_ne_zero d (E.start.lift_simple m.1)
  · have t : Tendsto E.start.lift (𝓝[fullBand] z) (𝓝[closedBall 0 1] (E.start.lift z)) :=
      k.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun _ i => E.start.onto_closed i
    exact l.comp_tendsto t

public theorem chart_cont (E : Passage S) : ContinuousOn E.start.chart E.withRims := by
  intro x m
  obtain ⟨f,a,-,h⟩ := continuation m
  exact (a.continuousAt.continuousWithinAt.congr_of_eventuallyEq
    (h.symm.filter_mono (nhdsWithin_mono _ (show E.withRims ⊆ fullBand from fun _ p => p.1)))
    (h.eq_of_nhdsWithin m.1).symm)

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
