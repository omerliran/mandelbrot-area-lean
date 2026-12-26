module

public import MandelbrotArea.TipTraceBasic

/-!
# Comparing tip tracks through two clearances
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {γ η : C(I,ℂ)}
  {K L : Set ℂ} {f : ℂ → ℂ} {A : I × ℂ → ℂ}

/-- Both tracks deform to the final path of the first clearance,
which the second clearance fixes pointwise. -/
public theorem Clearance.same_track (h : Clearance S K L A) (c : Continuous f)
    (b : EqOn f id (Clearance.keep A K L)) (v : MapsTo f (Clearance.traceSet A K) S.region)
    (k : ∀ t, γ t ∈ K) (l : γ 0 ∈ L) (r : γ 1 ∈ L) (e : ∀ t, η t = f (γ t)) :
    Same S.marks γ η := by
  let H : I × I → ℂ := fun q => A (q.1, γ q.2)
  have u : Continuous H := h.cont.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
  let ξ : C(I,ℂ) := ⟨fun t => H (1,t), u.comp (continuous_const.prodMk continuous_id)⟩
  have a : Same S.marks γ ξ := same_square H u (fun t => h.start (γ t)) (fun _ => rfl)
    (fun s => h.fixed s _ l) (fun s => h.fixed s _ r) (fun q _ _ => h.avoid q.1 _ (k q.2))
  have d : Same S.marks η ξ := by
    refine same_square (f ∘ H) (c.comp u)
      (fun t => (congrArg f (h.start (γ t))).trans (e t).symm)
      (fun t => b (Or.inr ⟨γ t, k t, rfl⟩))
      (fun s => (congrArg f (h.fixed s _ l)).trans (e 0).symm)
      (fun s => (congrArg f (h.fixed s _ r)).trans (e 1).symm) ?_
    intro q _ _
    have m : H q ∈ Clearance.traceSet A K :=
      ⟨(q.1, γ q.2), ⟨mem_univ _, k q.2⟩, rfl⟩
    exact disjoint_left.mp S.avoids_marks (v m)
  exact a.trans d.symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
