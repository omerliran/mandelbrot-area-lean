module

public import MandelbrotArea.DiskShortBasic

/-!
# Positive radial scaling in a chart containing one mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {M U : Set ℂ} {C : ℂ → ℂ} {γ : C(I,ℂ)}

/-- Scaling every chart coordinate by one positive factor preserves the marked class. -/
public theorem CapChart.radial_same (d : CapChart M U a C) (v : Horizontal M γ)
    (r : ∀ t, γ t ∈ U) (s : I) (p : 0 < s) :
    ∃ η : C(I,ℂ), Same M γ η ∧ ∀ t, η t = d.ray (r t) s := by
  let F (q : I × I) := d.ray (r q.2) (max s (unitInterval.symm q.1))
  have cont : Continuous F := d.ray_cont.comp_continuous
    (f := fun q : I × I => (γ q.2, max s (unitInterval.symm q.1)))
    ((γ.continuous.comp continuous_snd).prodMk
      (continuous_const.max (unitInterval.continuous_symm.comp continuous_fst)))
    (fun q => ⟨r q.2, mem_univ _⟩)
  have fixed (u t : I) (m : γ t ∈ M) : F (u,t) = γ t := by
    have eq := ((d.unique _ (r t)).mp m).trans d.center.symm
    change C (((max s (unitInterval.symm u)).val : ℂ) * invFunOn C disk (γ t)) = γ t
    rw [eq, d.diskMap.bij.injOn.leftInvOn_invFunOn (mem_ball_self one_pos), mul_zero]
  let η : C(I,ℂ) := ⟨fun t => F (1,t), cont.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨η, same_square F cont ?_ (fun _ => rfl) (fun u => fixed u 0 v.1)
    (fun u => fixed u 1 v.2.1) ?_, ?_⟩
  · intro t
    change d.ray (r t) (max s (unitInterval.symm 0)) = γ t
    rw [unitInterval.symm_zero, max_eq_right unitInterval.le_one', d.ray_tip]
  · intro q left right
    exact (d.ray_cap (r q.2) (v.2.2.2.2 q.2 left right)).miss _
      (p.trans_le (le_max_left _ _)).ne'
  intro t
  change d.ray (r t) (max s (unitInterval.symm 1)) = _
  rw [unitInterval.symm_one, max_eq_left p.le]

public theorem CapChart.peripheral (d : CapChart M U a C) (v : Horizontal M γ)
    (r : ∀ t, γ t ∈ U) : Peripheral M γ := by
  intro W w
  rw [(d.unique _ (r 0)).mp v.1, ← d.center] at w
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.mp
    ((d.diskMap.analytic _ (mem_ball_self one_pos)).continuousAt.preimage_mem_nhds w)
  let s : I := ⟨min δ 1, (lt_min pos one_pos).le, min_le_right _ _⟩
  have p : 0 < s.val := lt_min pos one_pos
  obtain ⟨η, same, scaled⟩ := d.radial_same v r s p
  refine ⟨η, same, fun t => ?_⟩
  rw [scaled]
  apply sub
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le]
  have small := mem_ball_zero_iff.mp (invFunOn_pos (d.diskMap.bij.surjOn (r t))).1
  exact (mul_lt_of_lt_one_right p small).trans_le (min_le_left _ _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
