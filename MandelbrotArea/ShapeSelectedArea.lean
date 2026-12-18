module

public import MandelbrotArea.ShapeSelection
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
A finite sum of rescaled component areas converges to the exact area of each layer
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

@[expose] public def mass (H : ↑components) (k : ℕ) :=
  jac H ^ 2 / 4 * ∑ G ∈ selected H k, volume.real G.val

public lemma selected_iff :
    G ∈ selected H k ↔ period G = period H*k ∧ ‖project H (central G)‖ ≤ 4 := by
  rw [mem_selected,project,norm_div,Complex.norm_two,distance]
  exact and_congr_right fun _ ↦ by constructor <;> intro e <;> linarith

public theorem selected_union (m : Step H 4 (1/4)) (b : Blocks H k 4 1) :
    slice H k = project H '' (⋃ G ∈ selected H k, G.val) := by
  classical
  ext s
  constructor
  · intro t
    obtain ⟨G,h,p⟩ := layer_of_member (show lift H s ∈ layer (period H*k) from t.2)
    have v := whole_component m h (show lift H s ∈ boundedReturns H from t.1) (Dirichlet.center_in G)
    have g : G ∈ selected H k := by
      rw [selected_iff]
      exact ⟨p,(selection m b p).mp v⟩
    exact ⟨lift H s,mem_biUnion g h,project_lift _ _⟩
  rintro ⟨x,u,rfl⟩
  obtain ⟨G,g,t⟩ := mem_iUnion₂.mp u
  rw [selected_iff] at g
  exact (slice_component_iff m t).mpr ⟨(selection m b g.1).mpr g.2,g.1⟩

public lemma slice_measure (m : Step H 4 (1/4)) (b : Blocks H k 4 1) :
    volume.real (slice H k) = mass H k := by
  have d : (selected H k : Set (↑components)).PairwiseDisjoint (fun G ↦ G.val) :=
    fun U _ V _ h ↦ components_disjoint U.property V.property (fun e ↦ h (Subtype.ext e))
  have c (G : ↑components) (_ : G ∈ selected H k) := (component_open G.property).measurableSet
  rw [selected_union m b,project_volume H (Finset.measurableSet_biUnion _ c),
    measureReal_biUnion_finset d c (fun G _ ↦ measure_ne_top_of_subset
      (component_sub G) Interior.finite_M)]
  rfl

public theorem mass_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {U : ι → ↑components} {radii : ι → ℝ} (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) (k : ℕ) :
    Tendsto (fun i ↦ mass (U i) k) l (𝓝 (Periods.area k)) := by
  obtain ⟨B,_,m⟩ := step (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<4)
  obtain ⟨C,_,b⟩ := blocks (by norm_num : (0:ℝ)<4) k one_pos
  apply (layer_limit v h k).congr'
  filter_upwards [v,h.eventually (eventually_ge_atTop B),h.eventually (eventually_ge_atTop C)]
    with i q t y
  exact slice_measure (m q t) (b q y)

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
