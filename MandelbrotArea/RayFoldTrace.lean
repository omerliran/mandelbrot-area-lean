module

public import MandelbrotArea.RayFoldBasic
import MandelbrotArea.RayFoldSlide
import MandelbrotArea.RayFoldDescent
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The strip homotopy in the marked plane

The slide fixes the edges and the collapsed row, so its value at a
point in the strip is independent of the coordinates chosen there.
The time product of the proper strip map gives continuity up to the
tip on the complement of the open slit.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M S O : Set ℂ} {L : ℝ} {R R' : Row L → ℂ}

public theorem Panel.trace (h : Panel M S O L R) (k : Reroute M S O L R R')
    (d : C(ℂ,ℂ)) (u : ∀ z, d (R z) = R' z) (a : ∀ z, z ∉ range R → d z = z) :
    ∃ H : I × ℂ → ℂ, ContinuousOn H (univ ×ˢ Sᶜ) ∧
      (∀ z ∉ S, H (0,z) = z) ∧ (∀ z ∉ S, H (1,z) = d z) ∧
      (∀ t z, z ∈ M → H (t,z) = z) ∧
      (∀ t z, z ∉ M → z ∉ S → H (t,z) ∉ M ∧ H (t,z) ∉ S) ∧
      (∀ t z, z ∈ O → z ∉ S → H (t,z) ∈ O) ∧
      (∀ t z, z ∉ O → H (t,z) = z) := by
  obtain ⟨J,c,start,finish,fixed,free,stay⟩ := h.slide k
  let H (y : I × ℂ) := if b : y.2 ∈ range R then J (y.1,Classical.choose b) else y.2
  have onR (t : I) (z : Row L) : H (t,R z) = J (t,z) := by
    have b : R z ∈ range R := mem_range_self z
    have eq : R (Classical.choose b) = R z := Classical.choose_spec b
    rw [show H (t,R z) = J (t,Classical.choose b) from dite_eq_left b]
    rcases h.cancel _ _ eq with l | ⟨l,r⟩
    · rw [l]
    rw [fixed t _ (fun p => p.1.ne l.symm),fixed t z (fun p => p.1.ne r.symm),eq]
  have off (t : I) (z : ℂ) (b : z ∉ range R) : H (t,z) = z := dite_eq_right b
  refine ⟨H,?_,?_,?_,?_,?_,?_,?_⟩
  · refine continuous_from_cover (isProperMap_id.prodMap h.proper)
      (isOpen_univ.prod h.op) ?_ ?_ continuous_snd ?_
    · rintro ⟨t,y⟩ ⟨_,z,_,rfl⟩
      exact ⟨(t,z),rfl⟩
    · exact (c.mono (fun _ b => b.2)).congr (fun z _ => onR z.1 z.2)
    rintro ⟨t,y⟩ _ b
    by_cases e : y ∈ range R
    · obtain ⟨z,rfl⟩ := e
      exact (onR t z).trans (fixed t z fun p => b ⟨trivial,z,p,rfl⟩)
    exact off t y e
  · intro y s
    by_cases e : y ∈ range R
    · obtain ⟨z,rfl⟩ := e
      exact (onR 0 z).trans (start z s)
    exact off 0 y e
  · intro y s
    by_cases e : y ∈ range R
    · obtain ⟨z,rfl⟩ := e
      rw [onR,finish z s,u]
    exact (off 1 y e).trans (a y e).symm
  · intro t y m
    by_cases e : y ∈ range R
    · obtain ⟨z,rfl⟩ := e
      exact (onR t z).trans (fixed t z fun p => p.1.ne ((h.marks z).mp m).symm)
    exact off t y e
  · intro t y m s
    by_cases e : y ∈ range R
    · obtain ⟨z,rfl⟩ := e
      have pos := z.1.property.1.lt_of_ne fun l => m ((h.marks z).mpr l.symm)
      rw [onR]
      exact free t z pos s
    rw [off t y e]
    exact ⟨m,s⟩
  · intro t y m s
    by_cases e : y ∈ range R
    · obtain ⟨z,rfl⟩ := e
      rw [onR]
      exact stay t z s
    rwa [off t y e]
  intro t y m
  exact off t y fun ⟨z,e⟩ => m (e ▸ h.inside z)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
