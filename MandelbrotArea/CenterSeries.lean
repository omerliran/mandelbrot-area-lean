module

public import MandelbrotArea.Uniformization
public import MandelbrotArea.FiniteData
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing the full radial sum by a positive series over algebraic centers

All components and only those components are indexed by centers. The
summands use coefficients of inverse multiplier branches specified by
two polynomial equations. Absolute summability is part of the proof.
-/

open Set Function MeasureTheory Metric
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

private lemma critical_of_center {a : ℂ} (hc : a ∈ centers) {U : ↑components}
    (ha : a ∈ U.val) : critical (period U-1) a = 0 := by
  obtain ⟨n,h⟩ := hc
  have z := cycleSystem_center h
  have ax := in_target.mp (show cycleSystem n (a,0) ∈ targetDisk by
    rw [z]; exact ⟨rfl,by simp⟩)
  obtain ⟨p,ap⟩ := mem_test.mp (period_spec U ha).1
  rw [← zero_start,Nat.sub_add_cancel (period_pos U)]
  exact ap.fixes ax

@[expose] public def componentOf (a : ↑centers) : ↑components :=
  ⟨connectedComponentIn attracting a.val,a.val,centers_subset a.property,rfl⟩

public lemma center_mem (a : ↑centers) : a.val ∈ (componentOf a).val :=
  mem_connectedComponentIn (centers_subset a.property)

public theorem center_bijection : Bijective componentOf := by
  constructor
  · intro a b e
    have m : b.val ∈ (componentOf a).val := by rw [e]; exact center_mem b
    exact Subtype.ext (center_unique (center_mem a) m
      (critical_of_center a.property (center_mem a)) (critical_of_center b.property m))
  · intro U
    obtain ⟨a,ha,h⟩ := component_center U
    refine ⟨⟨a,_,h⟩,Subtype.ext ?_⟩
    obtain ⟨x,_,hx⟩ := U.property
    change connectedComponentIn attracting a = U.val
    rw [← hx] at ha ⊢
    exact (connectedComponentIn_eq ha).symm

@[expose] public def index (a : ↑centers) := period (componentOf a) - 1

public lemma index_spec (a : ↑centers) :
    critical (index a) a = 0 ∧ ∀ i < index a, critical i a ≠ 0 :=
  ⟨critical_of_center a.property (center_mem a),first_center (center_mem a)⟩

public def inverseBranch (a : ↑centers) : Branch a.val (index a) 1 :=
  Classical.choice (full_branch (index_spec a).1 (index_spec a).2)

@[expose] public def coefficient (a : ↑centers) (k : ℕ) :=
  iteratedDeriv k (inverseBranch a).g 0 / k.factorial

@[expose] public def centerTerm (a : ↑centers) (k : ℕ) : ℝ :=
  π*k*‖coefficient a k‖^2

public theorem coefficient_one (a : ↑centers) :
    coefficient a 1 = (centerDerivative a.val (index a))⁻¹ := by
  simp only [coefficient,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one]
  exact eq_inv_of_mul_eq_one_right (inverseBranch a).derivative

public theorem center_hasSum (a : ↑centers) :
    HasSum (centerTerm a) (volume.real (componentOf a).val) := by
  let f := inverseBranch a
  have per : period (componentOf a) = index a + 1 :=
    (Nat.sub_add_cancel (period_pos _)).symm
  have fin := measure_ne_top_of_subset (component_sub (componentOf a)) Interior.finite_M
  have e := f.onto (center_mem a) per
  have sm := hasSum_volume_image_ball_one f.analytic f.injective (e.symm ▸ fin)
  rw [e] at sm
  exact sm

public theorem centers_total :
    HasSum (fun a : ↑centers ↦ volume.real (componentOf a).val) (volume.real attracting) := by
  have fin : volume attracting ≠ ⊤ := measure_ne_top_of_subset all_subset Interior.finite_M
  have s := ENNReal.summable_toReal (component_sum.symm ▸ fin :
    ∑' U : ↑components, volume U.val ≠ ⊤)
  have e := congrArg ENNReal.toReal component_sum
  rw [ENNReal.tsum_toReal_eq (fun U ↦ measure_ne_top_of_subset (component_sub U) Interior.finite_M)]
    at e
  apply (Equiv.hasSum_iff (f := fun U : ↑components ↦ volume.real U.val)
    (Equiv.ofBijective componentOf center_bijection)).mpr
  change HasSum _ (volume attracting).toReal
  rw [← e]
  exact s.hasSum

/-- A positive series with no component-area input terms. -/
public theorem center_series : HasSum (Function.uncurry centerTerm) (volume.real attracting) := by
  have row (a : ↑centers) : (∑' k, centerTerm a k) = volume.real (componentOf a).val :=
    (center_hasSum a).tsum_eq
  have sm : Summable (Function.uncurry centerTerm) := by
    apply (summable_prod_of_nonneg (fun z ↦
      show 0 ≤ centerTerm z.1 z.2 by unfold centerTerm; positivity)).mpr
    refine ⟨fun a ↦ (center_hasSum a).summable,?_⟩
    simp only [row]
    exact centers_total.summable
  have e := sm.tsum_prod
  simp only [Function.uncurry,row,centers_total.tsum_eq] at e
  exact e ▸ sm.hasSum

/-- Both sums in this formula are the actual sums of summable families. -/
public theorem radial_center_series :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((∑' x : ↑centers × ℕ, centerTerm x.1 x.2 : ℝ) : ℂ) := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [h]
  exact congrArg (fun t : ℝ ↦ -2*(t:ℂ)) center_series.tsum_eq.symm

end
end MandelbrotArea.Periods
