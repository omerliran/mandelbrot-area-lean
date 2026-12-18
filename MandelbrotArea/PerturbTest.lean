module

public import MandelbrotArea.PerturbCopyArea
public import MandelbrotArea.ShapeSelectedArea
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite center test valid simultaneously at all multiples
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

public def passed (H : ↑components) (k : ℕ) : Finset (↑components) := by
  classical
  exact (selected H k).filter (fun U ↦ ∀ i < k, ‖Shape.sample H i (central U)‖ ≤ 4)

public theorem mem_passed :
    U ∈ passed H k ↔ period U = period H*k ∧ (central U).val ∈ boundedReturns H := by
  classical
  rw [passed,Finset.mem_filter,selected_iff]
  refine ⟨fun ⟨⟨p,b⟩,v⟩ ↦ ⟨p,b,?_⟩,fun ⟨p,b⟩ ↦ ⟨⟨p,b.1⟩,fun i _ ↦ b.2 i⟩⟩
  intro i
  let a := (central U).val
  have q : IsPeriodicPt ((quad a)^[period H]) k 0 := by
    rw [IsPeriodicPt,IsFixedPt,← iterate_mul,← p,← Nat.sub_add_cancel (period_pos U),zero_start]
    exact (Renorm.Visits.central_hit U).hit
  have l : 0 < k := Nat.pos_of_mul_pos_left ((period_pos U).trans_eq p)
  have t : (quad a)^[period H*(i%k)] 0 = (quad a)^[period H*i] 0 := by
    rw [iterate_mul,iterate_mul]; exact q.iterate_mod_apply i
  change ‖Shape.sample H i a‖ ≤ 4
  rw [show Shape.sample H i a = Shape.sample H (i%k) a by rw [Shape.sample,Shape.sample,t]]
  exact v _ (Nat.mod_lt i l)

public theorem pass_union (m : Step H 4 (1/4)) (k : ℕ) :
    slice H k = project H '' (⋃ G ∈ passed H k, G.val) := by
  classical
  ext s
  constructor
  · intro t
    obtain ⟨G,h,p⟩ := layer_of_member (show lift H s ∈ layer (period H*k) from t.2)
    have v := whole_component m h (show lift H s ∈ boundedReturns H from t.1) (Dirichlet.center_in G)
    exact ⟨lift H s,mem_biUnion (mem_passed.mpr ⟨p,v⟩) h,project_lift _ _⟩
  rintro ⟨x,u,rfl⟩
  obtain ⟨G,g,t⟩ := mem_iUnion₂.mp u
  rw [mem_passed] at g
  exact (slice_component_iff m t).mpr g.symm

@[expose] public def picked (H : ↑components) (k : ℕ) :=
  jac H ^ 2 / 4 * ∑ G ∈ passed H k, volume.real G.val

public lemma pass_area (m : Step H 4 (1/4)) (k : ℕ) :
    localArea H k = picked H k := by
  have d : (passed H k : Set (↑components)).PairwiseDisjoint (fun G ↦ G.val) :=
    fun U _ V _ h ↦ components_disjoint U.property V.property (fun e ↦ h (Subtype.ext e))
  have c (G : ↑components) (_ : G ∈ passed H k) := (component_open G.property).measurableSet
  rw [localArea,pass_union m,project_volume H (Finset.measurableSet_biUnion _ c),
    measureReal_biUnion_finset d c (fun G _ ↦ measure_ne_top_of_subset
      (component_sub G) Interior.finite_M)]
  rfl

public theorem pass_total (m : Step H 4 (1/4)) :
    HasSum (picked H) (volume.real (attractors H)) :=
  (complete m).congr_fun fun k ↦ (pass_area m k).symm

public theorem pass_limit {ι : Type*} {l : Filter ι}
    {C : ι → ↑components} {radii : ι → ℝ}
    (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ (-2:ℂ) * (↑(∑' k, picked (C i) k) : ℂ))
      l (𝓝 (∑' w : UnitPoint, scaledRadial w.val)) := by
  apply (one_limit v h).congr'
  filter_upwards [late v h] with i t
  rw [(pass_total t).tsum_eq]

end
end MandelbrotArea.Periods.Perturbation
