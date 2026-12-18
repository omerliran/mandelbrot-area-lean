module

public import MandelbrotArea.BoundaryAtoms
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nonvanishing for summable critical orbits

The conclusion of Avila, Corollary A.4 for a quadratic polynomial
in the connectedness locus, by a direct argument. Summability
puts the critical value on the boundary of the bounded orbits.
A zero sum would make its unit atom invisible from the outside.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

public lemma accumulates (d : ∀ i, dyn c i ≠ 0)
    (u : Tendsto (fun i ↦ ‖(dyn c i)⁻¹‖) atTop (𝓝 0)) :
    c ∈ closure {p | Esc c p} := by
  apply Metric.mem_closure_iff.mpr
  intro R h
  by_contra! l
  obtain ⟨i,t⟩ := (u.eventually_lt_const (show 0 < R/6 by positivity)).exists
  rw [norm_inv,inv_eq_one_div,div_lt_div_iff₀ (norm_pos_iff.mpr (d i))
    (by norm_num : (0:ℝ) < 6)] at t
  have diff : Differentiable ℂ ((quad c)^[i]) :=
    (show Differentiable ℂ (quad c) from fun z ↦ (quad_deriv _ z).differentiableAt).iterate i
  have b (p : ℂ) (v : p ∈ sphere c (R/2)) : ‖(quad c)^[i] p‖ ≤ 3 := by
    by_contra! g
    have r := l p (show Esc c p from ⟨i,g.le⟩)
    rw [dist_comm,mem_sphere.mp v] at r
    linarith
  have w := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos h)
    diff.diffContOnCl b
  rw [(state c c i).2.deriv,le_div_iff₀ (half_pos h)] at w
  change ‖dyn c i‖ * _ ≤ _ at w
  linarith

public lemma no_return (d : ∀ i, dyn c i ≠ 0) (i : ℕ) (p : 0 < i) :
    track c i ≠ track c 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  intro e
  change (critical n c)^2+c = c at e
  have j := sq_eq_zero_iff.mp (add_right_cancel (e.trans (zero_add c).symm))
  exact d (n+1) (by rw [dyn_succ,j]; ring)

public theorem nonvanish (c : ℂ) (a : c ∈ M) (d : ∀ n, dyn c n ≠ 0)
    (s : Summable (fun n ↦ ‖(dyn c n)⁻¹‖)) :
    (∑' n, (dyn c n)⁻¹) ≠ 0 := by
  intro e
  let b := fun n ↦ (dyn c n)⁻¹
  have u : HasSum b 0 := by rw [← e]; exact s.of_norm.hasSum
  have v (i : ℕ) : b i = 2*track c i*b (i+1) := by
    have t : 2 * critical i c ≠ 0 :=
      left_ne_zero_of_mul (show 2 * critical i c * dyn c i ≠ 0 by rw [← dyn_succ]; exact d _)
    dsimp only [b,track]
    rw [dyn_succ,mul_inv,← mul_assoc,mul_inv_cancel₀ t,one_mul]
  have j : Silent (track c) b :=
    ⟨(crit_inside a).norm,u.summable,fun _ ↦ zero_annulus a u v⟩
  have w := j.first a (crit_inside a) (accumulates d s.tendsto_atTop_zero) (no_return d)
  exact inv_ne_zero (d 0) w

public theorem ae_no_expansion :
    ∀ᵐ c ∂volume.restrict exceptional, ¬ Expanding c :=
  ae_no_expansion_of_nonvanishing nonvanish

end
end MandelbrotArea.Periods.SummableOrbit
