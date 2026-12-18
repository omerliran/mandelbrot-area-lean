module

public import MandelbrotArea.ShapeLayerLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Vanishing errors outside the Mandelbrot set and on the attracting locus
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public lemma escapes (v : a ∉ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → a ∉ domain H := by
  obtain ⟨k,b⟩ : ∃ k : ℕ, 5 < ‖(quad a)^[k] 0‖ := by
    by_contra! t
    exact v ⟨5,t⟩
  obtain ⟨B,p,t⟩ := blocks (by norm_num : (0:ℝ) < 4) k (by norm_num : (0:ℝ) < 1)
  refine ⟨B,p,?_⟩
  intro H R w m y
  have j : lift H a ∈ boundedReturns H := y
  have g := (t w m).approx _ j.1 0 (by simp [phase]) k le_rfl
  rw [project_lift,show phase H (lift H a) 0 = 0 from mul_zero _] at g
  have h := norm_sub_norm_le ((quad a)^[k] 0) (sample H k (lift H a))
  rw [norm_sub_rev,sample] at h
  exact b.not_ge (by
    have f := j.2 k
    rw [sample] at f
    linarith only [g,h,f])

public theorem attained (t : a ∈ attracting) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → a ∈ attractors H := by
  change a ∈ ⋃ k, test k at t
  rw [← union_layer] at t
  obtain ⟨k,e⟩ := mem_iUnion.mp t
  obtain ⟨B,l,w⟩ := transfer e
  refine ⟨B,l,?_⟩
  intro H R v p
  have m := w v p
  exact ⟨m.1,mem_iUnion.mpr ⟨period H*k,(mem_layer.mp m.2).1⟩⟩

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {U : ι → ↑components} {radii : ι → ℝ}

private lemma vanish {S : ι → Set ℂ} {V : Set ℂ} (g : MeasurableSet V)
    (m : volume V ≠ ⊤) (t : ∀ i, MeasurableSet (S i)) (b : ∀ i, S i ⊆ V)
    (p : ∀ a, ∀ᶠ i in l, a ∉ S i) :
    Tendsto (fun i ↦ volume.real (S i)) l (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator l MeasurableSet.empty t g m
    (Eventually.of_forall b) (Eventually.of_forall fun a ↦
      (p a).mono fun _ y ↦ iff_of_false y (notMem_empty _))
  rw [measure_empty] at h
  simpa only [comp_def,ENNReal.toReal_zero,measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

public theorem excess (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    Tendsto (fun i ↦ volume.real (domain (U i) \ M)) l (𝓝 0) := by
  refine vanish measurableSet_closedBall measure_closedBall_lt_top.ne
    (fun i ↦ (domain_closed (U i)).measurableSet.diff M_measurable)
    (fun i ↦ sdiff_subset.trans (domain_bounded _)) ?_
  intro a
  by_cases y : a ∈ M
  · exact Eventually.of_forall fun _ u ↦ u.2 y
  obtain ⟨B,_,m⟩ := escapes y
  filter_upwards [v,h.eventually (eventually_ge_atTop B)] with i u t
  exact fun g ↦ m u t g.1

public theorem deficit (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    Tendsto (fun i ↦ volume.real (attracting \ attractors (U i))) l (𝓝 0) := by
  refine vanish attracting_open.measurableSet
    (measure_ne_top_of_subset all_subset Interior.finite_M)
    (fun i ↦ attracting_open.measurableSet.diff (attractors_measurable _))
    (fun _ ↦ sdiff_subset) ?_
  intro a
  by_cases y : a ∈ attracting
  · obtain ⟨B,_,m⟩ := attained y
    filter_upwards [v,h.eventually (eventually_ge_atTop B)] with i u t
    exact fun g ↦ g.2 (m u t)
  exact Eventually.of_forall fun _ u ↦ y u.1

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
