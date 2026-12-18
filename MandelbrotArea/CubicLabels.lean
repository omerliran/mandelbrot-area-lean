module

public import MandelbrotArea.CubicRoots
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bijection between cubic roots and period-three components

Every point in the period-three layer is counted once. The polynomial
trace formula holds on the whole multiplier disk of each component.
-/

open Filter Set Metric Function MeasureTheory MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

public lemma at_mult {a : ℂ} (ha : a ∈ domain) {y : ℂ} (hy : Attracts (param a) y 3) :
    (orbit (param a) y 3).2 = mult a := by
  obtain ⟨z,e,_,p⟩ := cycle a
  have h : Attracts (param a) z 3 := ⟨by decide,e,mult a,p ▸ deriv_three _ _,ha⟩
  exact (same_multiplier hy h).trans (((state _ _ _).2.unique (deriv_three _ _)).trans p)

namespace Label

variable (a : Label)

public lemma zero_mult : mult a.val = 0 := zeros.mp a.property

public lemma dom : a.val ∈ domain := by
  change ‖mult a.val‖ < 1
  rw [a.zero_mult]
  simp

public lemma critical_zero : critical 2 (param a.val) = 0 := by
  have e (z : ℂ) : critical 2 (param z) =
      param z*(mult z/8)*(2+param z-mult z/8) := by
    simp only [critical,id_eq,mult,param]
    ring
  rw [e,a.zero_mult]
  ring

@[expose] public def ctr : ↑centers := ⟨param a.val,2,a.critical_zero⟩
@[expose] public def comp := componentOf a.ctr

public lemma mem : param a.val ∈ a.comp.val := center_mem a.ctr

public lemma period_eq : period a.comp = 3 := by
  by_contra ne
  apply disjoint_left.mp (layer_disjoint ne) (period_spec a.comp a.mem)
  rw [layer_three]
  exact ⟨a.val,a.dom,rfl⟩

public lemma comp_injective : Injective comp := by
  intro a b h
  have t : a.ctr = b.ctr := center_bijection.injective h
  exact Subtype.ext (inj a.dom b.dom (congrArg Subtype.val t))

public lemma comp_surjective {C : ↑components} (h : period C = 3) : ∃ a : Label, a.comp = C := by
  obtain ⟨c,hc,z⟩ := component_center C
  have y := period_spec C hc
  rw [h,layer_three] at y
  rw [h,show 3-1 = (2:ℕ) by decide] at z
  obtain ⟨a,ha,rfl⟩ := y
  have t := cycleSystem_center z
  have b := in_target.mp (show cycleSystem 2 (param a,0) ∈ targetDisk by
    rw [t]; exact ⟨rfl,by simp⟩)
  have eq : mult a = 0 := (at_mult ha b).symm.trans (congrArg Prod.snd t)
  let k : Label := ⟨a,zeros.mpr eq⟩
  refine ⟨k,Subtype.ext ?_⟩
  obtain ⟨y,_,he⟩ := C.property
  change connectedComponentIn attracting (param a) = _
  rw [← he] at hc ⊢
  exact (connectedComponentIn_eq hc).symm

public theorem partition : (⋃ a : Label, a.comp.val) = layer 3 := by
  apply Subset.antisymm
  · exact iUnion_subset (fun a ↦ a.period_eq ▸ period_spec a.comp)
  · intro c hc
    have s : c ∈ attracting := mem_iUnion.mpr ⟨3,hc.1⟩
    rw [← components_cover] at s
    obtain ⟨C,hC⟩ := mem_iUnion.mp s
    have t : period C = 3 := by
      by_contra n
      exact disjoint_left.mp (layer_disjoint n) (period_spec C hC) hc
    obtain ⟨k,rfl⟩ := comp_surjective t
    exact mem_iUnion.mpr ⟨k,hC⟩

public theorem area_three :
    Periods.area 3 = ∑ a : Label, volume.real a.comp.val := by
  rw [Periods.area,← partition]
  apply measureReal_iUnion_fintype
  · intro a b ne
    exact components_disjoint a.comp.property b.comp.property
      fun e ↦ ne (comp_injective (Subtype.ext e))
  · exact fun k ↦ (component_open k.comp.property).measurableSet
  · exact fun k ↦ measure_ne_top_of_subset (component_sub k.comp) Interior.finite_M

public def branch : Branch (param a.val) 2 1 :=
  Classical.choice (full_branch a.critical_zero (by
    have t := first_center a.mem
    rw [a.period_eq] at t
    exact t))

public theorem onto : a.branch.g '' ball 0 1 = a.comp.val :=
  a.branch.onto a.mem a.period_eq

public theorem identity {z : ℂ} (hz : z ∈ domain) (h : param z ∈ a.comp.val) :
    a.branch.g (mult z) = param z := by
  rw [← a.onto] at h
  obtain ⟨t,ht,e⟩ := h
  obtain ⟨b,m⟩ := a.branch.multiplier ht
  rw [e] at b m
  rw [(at_mult hz b).symm.trans m,e]

end Label

end
end MandelbrotArea.Three
