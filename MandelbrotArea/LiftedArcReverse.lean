module

public import MandelbrotArea.LiftedArcBasic
import Ray.Dynamics.Multiple

/-!
# Local injectivity across the boundary of a lifted collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {x : ℂ} {ε : ℝ} {u : ℂ → ℂ}

/-- Near the axis the modulus identifies the side, and the lower values
determine the upper ones by reciprocal reflection. -/
public theorem Bank.local_one (d : Bank ε u) (i : x ∈ axis) (l : InjOn u (band ε))
    (k : InjOn u axis) : ∃ V ∈ 𝓝 x, InjOn u V := by
  let V := {z : ℂ | (‖u z‖ < 1 → z ∈ band ε) ∧ (‖u z‖ = 1 → z ∈ axis) ∧
    (1 < ‖u z‖ → conj z ∈ band ε) ∧ u z * conj (u (conj z)) = 1}
  refine ⟨V,?_,?_⟩
  · have j : x.im = 0 := i
    have o : IsOpen {z : ℂ | z.im < ε} := isOpen_lt Complex.continuous_im continuous_const
    have p : x.im < ε := j.trans_lt d.pos
    have q : (conj x).im < ε := by simpa [j] using d.pos
    filter_upwards [o.mem_nhds p,(o.preimage Complex.continuous_conj).mem_nhds q,
      d.outside x i,d.reciprocal x i] with z a b side eq
    rcases lt_trichotomy z.im 0 with h|h|h
    · have t := side h
      exact ⟨fun w => (t.not_ge w.le).elim,fun w => (t.ne w.symm).elim,
        fun _ => ⟨by simpa using h,b⟩,eq⟩
    · have t := d.unit z h
      exact ⟨fun w => (w.ne t).elim,fun _ => h,fun w => (w.ne t.symm).elim,eq⟩
    · have m : z ∈ band ε := ⟨h,a⟩
      have t := mem_ball_zero_iff.mp (d.inside m)
      exact ⟨fun _ => m,fun w => (t.ne w).elim,fun w => (t.not_ge w.le).elim,eq⟩
  intro z a w b e
  have eq := congrArg norm e
  rcases lt_trichotomy ‖u z‖ 1 with h|h|h
  · exact l (a.1 h) (b.1 (eq.symm.trans_lt h)) e
  · exact k (a.2.1 h) (b.2.1 (eq.symm.trans h)) e
  have t := h.trans_eq eq
  have ne : u w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans t)
  have prod := a.2.2.2
  rw [e] at prod
  have same := (starRingEnd ℂ).injective (mul_left_cancel₀ ne (prod.trans b.2.2.2.symm))
  exact (starRingEnd ℂ).injective (l (a.2.2.1 h) (b.2.2.1 t) same)

public theorem Bank.simple (d : Bank ε u) (i : x ∈ axis) (l : InjOn u (band ε))
    (k : InjOn u axis) : deriv u x ≠ 0 := by
  obtain ⟨V,h,j⟩ := d.local_one i l k
  exact (j.mono interior_subset).deriv_ne_zero isOpen_interior
    (mem_interior_iff_mem_nhds.mpr h) (d.regular x i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
