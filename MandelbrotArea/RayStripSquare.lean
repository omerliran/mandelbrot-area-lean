module

public import MandelbrotArea.RayStripBasic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

/-!
# Lifting a strip with its finite endpoint

The nonzero part of the radicand contains the entire open band and
possibly its initial point, so it is convex. Lift there from the chosen
interior root. At a zero the square identity gives continuity by modulus.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x z : ℂ} {P : ℂ ≃ₜ ℂ} {L : ℝ}
  {α : C(ℝ,ℂ)} {C₀ : ℝ × ℝ → ℂ}

private lemma band_between {S : Set (ℝ × ℝ)} (p : 0 < L)
    (sub : band L ⊆ S) (top : S ⊆ insert (0,0) (band L)) : Convex ℝ S := by
  have c : Convex ℝ (band L) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have o : IsOpen (band L) := isOpen_Ioo.prod isOpen_Ioo
  have cl : ((0,0) : ℝ × ℝ) ∈ closure (band L) := by
    rw [band,closure_prod_eq,closure_Ioo p.ne]
    exact ⟨⟨le_rfl,p.le⟩,subset_closure ⟨neg_lt_zero.mpr p,p⟩⟩
  have e : S ⊆ closure (band L) := top.trans (insert_subset_iff.mpr ⟨cl,subset_closure⟩)
  have u : band L ⊆ interior (band L) := o.interior_eq.ge
  refine convex_iff_openSegment_subset.mpr ?_
  intro a ha b hb
  rcases top ha with rfl|v
  · rcases top hb with rfl|w
    · rw [openSegment_same]
      exact singleton_subset_iff.mpr ha
    exact (c.openSegment_closure_interior_subset_interior cl (u w)).trans
      (interior_subset.trans sub)
  exact (c.openSegment_interior_closure_subset_interior (u v) (e hb)).trans
    (interior_subset.trans sub)

private lemma root_on_band {g : ℝ × ℝ → ℂ} (p : 0 < L)
    (a : ContinuousOn g (insert (0,0) (band L))) (nz : ∀ y ∈ band L, g y ≠ 0)
    {b : ℝ × ℝ} (u : b ∈ band L) (d : z^2 = g b) :
    ∃ f : ℝ × ℝ → ℂ, ContinuousOn f (insert (0,0) (band L)) ∧ f b = z ∧
      ∀ y ∈ insert (0,0) (band L), f y ^ 2 = g y := by
  let T := insert ((0,0) : ℝ × ℝ) (band L)
  let S := {y ∈ T | g y ≠ 0}
  have sub : band L ⊆ S := fun y hy => ⟨mem_insert_of_mem _ hy,nz y hy⟩
  have top : S ⊆ T := fun _ hy => hy.1
  have c : Convex ℝ S := band_between p sub top
  let _ : ContractibleSpace S := c.contractibleSpace ⟨b,sub u⟩
  let _ : LocallyPathConnectedSpace S := c.locallyPathConnectedSpace
  let G : C(S,ℂ) := ⟨fun y => g y,continuousOn_iff_continuous_domRestrict.mp (a.mono top)⟩
  obtain ⟨F,⟨base,lift⟩,_⟩ := (isCoveringMapOn_npow 2 (𝕜 := ℂ) (by norm_num)
    ).existsUnique_continuousMap_lifts G (a₀ := ⟨b,sub u⟩) (e₀ := z) d
      (fun y => y.property.2)
  let f := fun y => if hy : y ∈ S then F ⟨y,hy⟩ else 0
  have val (y) (hy : y ∈ S) : f y = F ⟨y,hy⟩ := dite_eq_left hy
  have reg : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun y => (val _ y.property).symm
  have eq (y) (hy : y ∈ T) : f y ^ 2 = g y := by
    by_cases h : y ∈ S
    · rw [val y h]
      exact congrFun lift ⟨y,h⟩
    have e : g y = 0 := by_contra fun v => h ⟨hy,v⟩
    rw [show f y = 0 from dite_eq_right h,e,zero_pow (by decide : 2 ≠ 0)]
  refine ⟨f,?_,(val _ (sub u)).trans base,eq⟩
  intro y hy
  by_cases n : g y ≠ 0
  · apply (reg y ⟨hy,n⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin ((a y hy).preimage_mem_nhdsWithin
      (isClosed_singleton.isOpen_compl.mem_nhds (show g y ∈ ({0} : Set ℂ)ᶜ from n)))
  have e : g y = 0 := not_not.mp n
  have r : f y = 0 := eq_zero_of_pow_eq_zero ((eq _ hy).trans e)
  rw [ContinuousWithinAt,r]
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp (a y hy)
    (ε^2) (sq_pos_of_pos pos)] with v hv bound
  rw [e,dist_zero_right,← eq v hv,norm_pow] at bound
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 pos.le bound

public theorem band_lift (h : RayChart (labels m x) α L C₀) (w : Cycles m x P)
    (p : 0 < m) {b : ℝ × ℝ} (u : b ∈ band L) (d : (P ∘ quad x) z = C₀ b) :
    ∃ C₁ : ℝ × ℝ → ℂ, ContinuousOn C₁ (insert (0,0) (band L)) ∧ C₁ b = z ∧
      ∀ y ∈ insert (0,0) (band L), (P ∘ quad x) (C₁ y) = C₀ y := by
  have crit : P x ∈ labels m x := by
    refine ⟨1,p,?_⟩
    have e := w.cycle 0 (Nat.zero_le m)
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p),iterate_zero_apply,quad,
      zero_pow (by decide : 2 ≠ 0),zero_add] at e
    exact e.symm
  let g := fun y => P.symm (C₀ y) - x
  have a : ContinuousOn g (insert (0,0) (band L)) :=
    (P.symm.continuous.comp_continuousOn h.cont).sub continuousOn_const
  have nz (y) (hy : y ∈ band L) : g y ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    exact h.free hy ((P.symm_apply_eq.mp e).symm ▸ crit)
  have e : z^2 = g b := by
    rw [show g b = P.symm (C₀ b) - x from rfl,← d,comp_apply,P.symm_apply_apply,quad,
      add_sub_cancel_right]
  obtain ⟨C₁,v,base,sq⟩ := root_on_band h.pos a nz u e
  refine ⟨C₁,v,base,fun y hy => ?_⟩
  rw [comp_apply,quad,sq y hy,show g y = P.symm (C₀ y) - x from rfl,sub_add_cancel,
    P.apply_symm_apply]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
