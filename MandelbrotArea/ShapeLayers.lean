module

public import MandelbrotArea.ShapeWhole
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Whole components and exact period divisibility in the bounded-return region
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

@[expose] public def slice (H : ↑components) (k : ℕ) : Set ℂ :=
  domain H ∩ lift H ⁻¹' layer (period H*k)

@[expose] public def attractors (H : ↑components) : Set ℂ :=
  domain H ∩ lift H ⁻¹' attracting

public lemma slice_measurable (H : ↑components) (k : ℕ) : MeasurableSet (slice H k) :=
  (domain_closed H).measurableSet.inter ((layer_measurable _).preimage
    (continuous_iff_continuousAt.mpr fun x ↦ (lift_analytic H x).continuousAt).measurable)

public lemma attractors_measurable (H : ↑components) : MeasurableSet (attractors H) :=
  (domain_closed H).measurableSet.inter (attracting_open.measurableSet.preimage
    (continuous_iff_continuousAt.mpr fun x ↦ (lift_analytic H x).continuousAt).measurable)

public lemma layer_of_member (h : a ∈ layer q) :
    ∃ G : ↑components, a ∈ G.val ∧ period G = q := by
  have t : a ∈ attracting := mem_iUnion.mpr ⟨q,h.1⟩
  rw [← components_cover] at t
  obtain ⟨G,u⟩ := mem_iUnion.mp t
  exact ⟨G,u,Classical.byContradiction fun v ↦ disjoint_left.mp (layer_disjoint v) (period_spec G u) h⟩

public theorem divisible (m : Step H 4 (1/4)) (t : x ∈ G.val) (b : x ∈ boundedReturns H) :
    period H ∣ period G := by
  have u := whole_component m t b (Dirichlet.center_in G)
  have e : (quad (central G).val)^[period G] 0 = 0 := by
    rw [← Nat.sub_add_cancel (period_pos G),zero_start]
    exact (central_hit G).hit
  refine Nat.dvd_of_mod_eq_zero (Classical.byContradiction fun w ↦ ?_)
  have g := m.avoid _ u.1 _ (u.2 (period G / period H)) _
    (Nat.pos_of_ne_zero w) (Nat.mod_lt (period G) (period_pos H))
  rw [← iterate_add_apply,Nat.mod_add_div,e,phase,mul_zero,norm_zero] at g
  norm_num at g

public theorem union_slices (m : Step H 4 (1/4)) : (⋃ k, slice H k) = attractors H := by
  ext s
  constructor
  · intro t
    obtain ⟨k,w⟩ := mem_iUnion.mp t
    have q : lift H s ∈ layer (period H*k) := w.2
    exact ⟨w.1,mem_iUnion.mpr ⟨_,q.1⟩⟩
  intro t
  have b : lift H s ∈ attracting := t.2
  rw [← components_cover] at b
  obtain ⟨G,f⟩ := mem_iUnion.mp b
  obtain ⟨k,d⟩ := divisible m f t.1
  exact mem_iUnion.mpr ⟨k,t.1,show lift H s ∈ layer (period H*k) by
    rw [← d]; exact period_spec G f⟩

public lemma slice_component_iff (m : Step H 4 (1/4)) (v : x ∈ G.val) :
    project H x ∈ slice H k ↔
      (central G).val ∈ boundedReturns H ∧ period G = period H*k := by
  simp only [slice,domain,mem_inter_iff,mem_preimage,lift_project]
  exact ⟨fun ⟨b,w⟩ ↦ ⟨whole_component m v b (Dirichlet.center_in G),
      Classical.byContradiction fun e ↦ disjoint_left.mp (layer_disjoint e) (period_spec G v) w⟩,
    fun ⟨h,p⟩ ↦ ⟨whole_component m (Dirichlet.center_in G) h v,by rw [← p]; exact period_spec G v⟩⟩

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
