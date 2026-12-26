import AreaBridge
import OrbitWitness.B14

/-!
# Exceptional area and the common scalar

The four nonrenormalizable cases, finite transfer and the infinite-return
estimate are all discharged here. The last equivalence identifies the
remaining finite-expression problem. No finite expression is asserted.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace ScienceJournal

theorem branches : Branches := from_boundary OrbitWitness.accepted

theorem exceptional_null :
    MeasureTheory.volume MandelbrotArea.Periods.exceptional = 0 :=
  branches.exceptional_null

theorem radial_sum :
    MandelbrotArea.Periods.RadialConvergence ∧
    HasSum (fun w : {z : ℂ | ‖z‖ = 1} ↦ MandelbrotArea.Periods.scaledRadial w.val)
      (-2 * (volume.real MandelbrotArea.M : ℂ)) :=
  branches.radial

/-- These are the exact two goal statements from the swarm. The equality
of their truth values does not assume the existence of either expression. -/
theorem finite_expression_iff :
    (MeasureTheory.volume MandelbrotArea.M ≠ ⊤ ∧
     ∃ e : MandelbrotArea.ClosedForm, e.valid ∧
       e.value = ((MeasureTheory.volume.real MandelbrotArea.M : ℝ) : ℂ)) ↔
    (MandelbrotArea.Periods.RadialConvergence ∧
     ∃ e : MandelbrotArea.ClosedForm, e.valid ∧
       HasSum (fun w : {z : ℂ | ‖z‖ = 1} ↦ MandelbrotArea.Periods.scaledRadial w.val) e.value) := by
  constructor
  · rintro ⟨_, e, he, hv⟩
    refine ⟨radial_sum.1, .mul (.rational (-2)) e, ⟨trivial,he⟩, ?_⟩
    simpa only [MandelbrotArea.ClosedForm.value, Rat.cast_neg, Rat.cast_ofNat, hv]
      using radial_sum.2
  rintro ⟨_,e,he,hv⟩
  refine ⟨_root_.MandelbrotArea.Interior.finite_M, .div e (.rational (-2)),
    ⟨he,trivial,by norm_num [MandelbrotArea.ClosedForm.value]⟩, ?_⟩
  have h := hv.unique radial_sum.2
  rw [MandelbrotArea.ClosedForm.value,h]
  norm_num [MandelbrotArea.ClosedForm.value]

end ScienceJournal

namespace MandelbrotArea.Periods.Exact

theorem exceptional_null : volume exceptional = 0 := ScienceJournal.branches.project_null

theorem boundary_null : volume (frontier M) = 0 := ScienceJournal.branches.boundary_null

/-- Upper minus attracting grid area tends to zero. -/
theorem grid_gap :
    Tendsto (fun n : ℕ => (36 - (Grid.outside n : ℝ)) - (Grid.inside n : ℝ))
      atTop (𝓝 0) := ScienceJournal.branches.grid

/-- The rational grid search terminates at every prescribed dyadic tolerance. -/
theorem grid_terminates :
    ∀ j : ℕ, ∃ n : ℕ, Grid.gap n < (1/2:ℚ)^j :=
  Grid.zero_iff.mp exceptional_null

theorem period_areas :
    HasSum (fun n => volume.real (layer n)) (volume.real M) := ScienceJournal.branches.layer_sum

theorem component_areas :
    HasSum (fun U : ↑components => volume.real U.val) (volume.real M) :=
  ScienceJournal.branches.component_sum

theorem F_at_one :
    F 1 = 1 - (∑' n, volume.real (layer n)) / Real.pi :=
  full_measure_iff.mpr exceptional_null

theorem lambert_limit :
    Tendsto (fun x => 2 * L x - 4 * L (x^2)) (𝓝[<] 1) (𝓝 (volume.real M)) :=
  ScienceJournal.branches.lambert_limit

theorem radial_sum :
    HasSum (fun w : {z : ℂ | ‖z‖ = 1} => scaledRadial w.val)
      (-2 * (volume.real M : ℂ)) := ScienceJournal.branches.radial_sum

end MandelbrotArea.Periods.Exact

#print axioms ScienceJournal.exceptional_null
#print axioms ScienceJournal.radial_sum
#print axioms ScienceJournal.finite_expression_iff
#print axioms MandelbrotArea.Periods.Exact.exceptional_null
#print axioms MandelbrotArea.Periods.Exact.boundary_null
#print axioms MandelbrotArea.Periods.Exact.grid_gap
#print axioms MandelbrotArea.Periods.Exact.grid_terminates
#print axioms MandelbrotArea.Periods.Exact.period_areas
#print axioms MandelbrotArea.Periods.Exact.component_areas
#print axioms MandelbrotArea.Periods.Exact.F_at_one
#print axioms MandelbrotArea.Periods.Exact.lambert_limit
#print axioms MandelbrotArea.Periods.Exact.radial_sum
