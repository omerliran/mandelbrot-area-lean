module

public import MandelbrotArea.CommonReturnTrails
import MandelbrotArea.TargetChart
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.CompactOpen

/-!
# Joining paths in a disk and across a common component
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {D E U : Set ℂ} {a c : ℂ} {γ η : C(I,ℂ)}

/-- Choose a path in the disk, taking the constant path if both
marked endpoints are zero. -/
public theorem Round.path (h : Round D) (s : a ∈ D) (t : c ∈ D) :
    ∃ γ ∈ trails a c D, a = 0 → c = 0 → γ = 0 := by
  by_cases p : a = 0 ∧ c = 0
  · obtain ⟨rfl,rfl⟩ := p
    exact ⟨0,⟨rfl,rfl,fun _ ↦ s⟩,fun _ _ ↦ rfl⟩
  obtain ⟨γ,u⟩ := (h.opened.isConnected_iff_isPathConnected.mp
    ⟨⟨a,s⟩,h.connected⟩).joinedIn a s c t
  exact ⟨γ.toContinuousMap,⟨γ.source,γ.target,u⟩,fun i j ↦ (p ⟨i,j⟩).elim⟩

/-- Interpolation in inverse disk coordinates fixes the two endpoints
and gives a continuous path in the space of admissible paths. -/
public theorem Round.join (h : Round D) (s : γ ∈ trails a c D) (t : η ∈ trails a c D) :
    JoinedIn (trails a c D) γ η := by
  obtain ⟨f,d⟩ := h
  let g := invFunOn f disk
  have back (z) (m : z ∈ D) : f (g z) = z := d.bij.invOn_invFunOn.2 m
  have mem (z) (m : z ∈ D) : g z ∈ disk := (invFunOn_pos (d.bij.surjOn m)).1
  let H := fun p : I × I ↦ (1-(p.1:ℝ)) • g (γ p.2) + (p.1:ℝ) • g (η p.2)
  have rangeH (p : I × I) : H p ∈ disk :=
    (convex_ball (0:ℂ) 1) (mem _ (s.2.2 p.2)) (mem _ (t.2.2 p.2))
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)
  have left : Continuous (g ∘ γ) := d.inverse.continuousOn.comp_continuous γ.continuous s.2.2
  have right : Continuous (g ∘ η) := d.inverse.continuousOn.comp_continuous η.continuous t.2.2
  have cont : Continuous H :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (left.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (right.comp continuous_snd))
  let F : C(I × I,ℂ) :=
    ⟨f ∘ H,d.analytic.continuousOn.comp_continuous cont rangeH⟩
  have first : F.curry 0 = γ := by
    ext y
    change f (H (0,y)) = γ y
    simpa [H] using back _ (s.2.2 y)
  have last : F.curry 1 = η := by
    ext y
    change f (H (1,y)) = η y
    simpa [H] using back _ (t.2.2 y)
  refine ⟨⟨F.curry,first,last⟩,fun u ↦ ?_⟩
  refine ⟨?_,?_,fun y ↦ d.bij.mapsTo (rangeH (u,y))⟩
  · change f (H (u,0)) = a
    unfold H
    simp only [s.1,t.1,← add_smul,sub_add_cancel,one_smul]
    exact back a (s.1 ▸ s.2.2 0)
  · change f (H (u,1)) = c
    unfold H
    simp only [s.2.1,t.2.1,← add_smul,sub_add_cancel,one_smul]
    exact back c (s.2.1 ▸ s.2.2 1)

/-- A path in the common open component permits transfer between the
two disk homotopies even when their intersection is disconnected. -/
public theorem Round.bridge (h : Round D) (k : Round E) (i : D ⊆ U) (j : E ⊆ U)
    (r : a ∈ connectedComponentIn (D ∩ E) c)
    (s : γ ∈ trails a c D) (t : η ∈ trails a c E) :
    JoinedIn (trails a c U) γ η := by
  have z : c ∈ D ∩ E := ⟨s.2.1 ▸ s.2.2 1,t.2.1 ▸ t.2.2 1⟩
  have o : IsOpen (connectedComponentIn (D ∩ E) c) :=
    (h.opened.inter k.opened).connectedComponentIn
  obtain ⟨θ,p⟩ := (o.isConnected_iff_isPathConnected.mp
    ⟨⟨a,r⟩,isPreconnected_connectedComponentIn⟩).joinedIn a r c (mem_connectedComponentIn z)
  have common : θ.toContinuousMap ∈ trails a c (D ∩ E) :=
    ⟨θ.source,θ.target,fun u ↦ connectedComponentIn_subset _ _ (p u)⟩
  exact ((h.join s (trails_mono inter_subset_left common)).mono (trails_mono i)).trans
    ((k.join (trails_mono inter_subset_right common) t).mono (trails_mono j))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
