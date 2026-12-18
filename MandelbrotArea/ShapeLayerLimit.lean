module

public import MandelbrotArea.ShapeReverse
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
Area convergence at each fixed relative period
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

public theorem agreement (e : a ∉ neutral) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → (a ∈ slice H k ↔ a ∈ layer k) := by
  rcases k.eq_zero_or_pos with rfl|p
  · exact ⟨1,one_pos,fun {_ _} _ _ ↦ by simp [slice,layer_zero]⟩
  by_cases h : a ∈ attracting
  · change a ∈ ⋃ j, test j at h
    rw [← union_layer] at h
    obtain ⟨j,l⟩ := mem_iUnion.mp h
    obtain ⟨B,t,m⟩ := transfer l
    refine ⟨B,t,?_⟩
    intro H R w v
    by_cases q : j = k
    · subst j
      exact iff_of_true (m w v) l
    refine iff_of_false ?_ (disjoint_left.mp (layer_disjoint q) l)
    intro g
    have d : period H*j ≠ period H*k := fun u ↦ q (Nat.eq_of_mul_eq_mul_left (period_pos H) u)
    exact disjoint_left.mp (layer_disjoint d) (show lift H a ∈ layer (period H*j)
      from (m w v).2) g.2
  have g : a ∉ test k := fun b ↦ h (mem_iUnion.mpr ⟨_,b⟩)
  obtain ⟨B,t,m⟩ := reverse p g e
  exact ⟨B,t,fun {_ _} w v ↦ iff_of_false (m w v) (fun u ↦ g u.1)⟩

variable {ι : Type*} {l : Filter ι} {U : ι → ↑components} {radii : ι → ℝ}

public theorem ae_agreement (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    ∀ᵐ a : ℂ ∂volume, ∀ k : ℕ, ∀ᶠ i in l, a ∈ slice (U i) k ↔ a ∈ layer k := by
  have e : ∀ᵐ a : ℂ ∂volume, a ∉ neutral := by
    rw [ae_iff]
    simpa using neutral_null
  filter_upwards [e] with a q
  intro k
  obtain ⟨B,_,m⟩ := agreement q k
  filter_upwards [v,h.eventually (eventually_ge_atTop B)] with i b c
  exact m b c

public theorem layer_limit [l.IsCountablyGenerated] (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) (k : ℕ) :
    Tendsto (fun i ↦ volume.real (slice (U i) k)) l (𝓝 (Periods.area k)) := by
  have t := tendsto_measure_of_ae_tendsto_indicator l (layer_measurable k)
    (fun i ↦ slice_measurable (U i) k) measurableSet_closedBall measure_closedBall_lt_top.ne
    (Eventually.of_forall fun i ↦ inter_subset_left.trans (domain_bounded (U i))) (μ:=volume)
    ((ae_agreement v h).mono fun _ a ↦ a k)
  exact (ENNReal.tendsto_toReal (measure_ne_top_of_subset
    (sdiff_subset.trans (test_subset k)) Interior.finite_M)).comp t

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
