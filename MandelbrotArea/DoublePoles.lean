module

public import MandelbrotArea.Exterior
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No cancellation of the double poles

The same pole may be visited several times. Its leading coefficient
is its positive multiplicity, regardless of the simple-pole coefficients.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def pole (u b z : ℂ) := 1/(z-u)^2 + b/(z-u)

@[expose] public def differential (q : ℕ) (p b : ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ Finset.range q, pole (p i) (b i) z

public theorem double_pole {q : ℕ} (hq : 0 < q) {p : ℕ → ℂ} (b : ℕ → ℂ)
    (avoid : ∀ z : ℂ, 3 < ‖z‖ → ∀ i < q, z ≠ p i) :
    ¬ ∀ z : ℂ, 3 < ‖z‖ → ‖z‖ < 4 → differential q p b z = 0 := by
  classical
  intro vanish
  let s := (Finset.range q).image p
  let P (i : ℕ) (z : ℂ) :=
    (1+b i*(z-p i)) * ∏ w ∈ s.erase (p i), (z-w)^2
  let H (z : ℂ) := ∑ i ∈ Finset.range q, P i z
  have d : Differentiable ℂ H := by
    unfold H P
    fun_prop
  have loc : H =ᶠ[𝓝 ((7/2:ℝ):ℂ)] (fun _ ↦ 0) := by
    have e : ‖((7/2:ℝ):ℂ)‖ = 7/2 := Complex.norm_of_nonneg (by norm_num)
    filter_upwards [continuous_norm.continuousAt.eventually
      (Ioo_mem_nhds (show 3 < ‖((7/2:ℝ):ℂ)‖ by rw [e]; norm_num)
        (show ‖((7/2:ℝ):ℂ)‖ < 4 by rw [e]; norm_num))] with z hz
    have he : H z = differential q p b z * ∏ w ∈ s, (z-w)^2 := by
      rw [differential, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have nz := sub_ne_zero.mpr (avoid z hz.1 i (Finset.mem_range.mp hi))
      have mem : p i ∈ s := Finset.mem_image_of_mem p hi
      unfold P
      rw [← Finset.mul_prod_erase s (fun w ↦ (z-w)^2) mem,pole]
      field_simp
    rw [he,vanish z hz.1 hz.2,zero_mul]
  have an : AnalyticOnNhd ℂ H univ := fun z _ ↦ d.analyticAt z
  have all := an.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ _) loc
  let v := ∏ w ∈ s.erase (p 0), (p 0 - w)^2
  have nv : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw ↦
    pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm)
  have mem : p 0 ∈ s := Finset.mem_image_of_mem p (Finset.mem_range.mpr hq)
  have h (i) : P i (p 0) = (if p i = p 0 then 1 else 0) * v := by
    by_cases h : p i = p 0
    · simp [P,h,v]
    · have x : p 0 ∈ s.erase (p i) := Finset.mem_erase.mpr ⟨Ne.symm h,mem⟩
      unfold P
      rw [Finset.prod_eq_zero x (by simp),mul_zero,ite_eq_right h,zero_mul]
  have m := all (mem_univ (p 0))
  change H (p 0) = 0 at m
  unfold H at m
  simp_rw [h] at m
  rw [← Finset.sum_mul,Finset.sum_boole] at m
  have plus : 0 < ((Finset.range q).filter fun i ↦ p i = p 0).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,rfl⟩⟩
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr plus.ne') nv) m

end
end MandelbrotArea.Periods
