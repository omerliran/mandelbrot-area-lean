module

public import MandelbrotArea.RadialSumWindowTail
public import MandelbrotArea.RadialSumExchange
public import MandelbrotArea.StationaryRegularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Absolute convergence on the full product of charts and Taylor orders

A common multiplier collar bounds all derivative coefficients by a geometric
sequence times the conformal radius of their component. The squared Wiener
norms are summable, including the main cardioid.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.Affine
noncomputable section
open NeutralCycle Arc

/-- One summable envelope for the derivative modes relative to the first
mode, independent of the period. -/
public theorem modes_envelope :
    ∃ w : ℕ → ℝ, Summable w ∧ ∀ (U : ↑components) i,
      ‖modes U i‖ ≤ w i * ‖modes U 0‖ := by
  obtain ⟨R,o,h⟩ := Stationary.uniform_regularity
  obtain ⟨L,p,om⟩ := Sheets.omission
  let T := min (min R 2) L
  have x : 1 < T := lt_min (lt_min o (by norm_num)) p
  have b : T ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have t : T ≤ 2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨D,_,g⟩ := Sheets.growth x t
  let r := (1+T)/2
  have big : 1 < r := by unfold r; linarith
  have pos : 0 < r := zero_lt_one.trans big
  have sm : r < T := by unfold r; linarith
  have v : Summable fun i : ℕ ↦ (i:ℝ) * r⁻¹ ^ i := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r⁻¹‖ < 1 by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_lt_one_of_one_lt₀ big)
  refine ⟨_,((summable_nat_add_iff 1).2 v).mul_right D,?_⟩
  intro U i
  obtain ⟨F,k⟩ := Sheets.extend (h.mono b) x t U
  have m := g k (om (min_le_right _ _) k)
  have d : DiffContOnCl ℂ (fun z ↦ F z - (central U).val) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ pos.ne']
    exact (k.analytic.differentiableOn.mono (closedBall_subset_ball sm)).sub_const _
  have C := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (i+1) pos d
    (fun z hz ↦ by
      rw [← dist_eq_norm]
      exact m z (mem_sphere_zero_iff_norm.mp hz).le)
  have eq : Dirichlet.g U =ᶠ[𝓝 0] F :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one) (fun _ hz ↦ (k.agrees hz).symm)
  have sc : ‖modes U 0‖ = 1 / jac U := by
    rw [modes_link,coefficient]
    simp only [Nat.cast_zero, zero_add, one_mul, Nat.factorial_one, Nat.cast_one, div_one,
      iteratedDeriv_one]
    rw [eq_div_iff (jac_pos U).ne',mul_comm]
    exact Perturbation.Atlas.deriv_id U
  rw [iteratedDeriv_succ',deriv_sub_const_fun,← iteratedDeriv_succ'] at C
  change ‖modes U i‖ ≤ ((↑(i+1) : ℝ) * r⁻¹ ^ (i+1) * D) * ‖modes U 0‖
  rw [sc,modes_link,coefficient,show (inverseBranch (central U)).g = Dirichlet.g U from rfl,
    eq.iteratedDeriv_eq,norm_mul,norm_div,Complex.norm_natCast,← Nat.cast_succ,Complex.norm_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right C (by positivity)) (Nat.cast_nonneg _))
  have nf : 0 < ((i+1).factorial:ℝ) := by positivity
  rw [inv_pow]
  field_simp
  exact le_rfl

public theorem wiener_summable : Summable wiener := by
  obtain ⟨w,hs,h⟩ := modes_envelope
  apply Summable.of_nonneg_of_le _ _ (component_total.summable.mul_left ((∑' i, w i)^2))
  · intro U
    unfold wiener
    split <;> positivity
  intro U
  unfold wiener
  split
  · positivity
  have b := (modes_summable U).norm.tsum_le_tsum (h U) (hs.mul_right ‖modes U 0‖)
  rw [tsum_mul_right] at b
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg (fun _ ↦ norm_nonneg _)) b 2)
    Real.pi_pos.le).trans ?_
  rw [mul_pow,mul_left_comm]
  have a := modes_bound U 0
  simp only [Nat.cast_zero,zero_add,one_mul] at a
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

namespace Quadratic.Reciprocal.Fold.Average.Windows
variable {s : ℝ}

private theorem all_pairs :
    Summable (fun p : ↑components × (ℕ × ℕ) ↦ ‖pair p.2 p.1‖) := by
  obtain ⟨w,hs,h⟩ := modes_envelope
  have D := summable_mul_of_summable_norm hs.norm hs.norm
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _
    (summable_mul_of_summable_norm (pair_sum (0,0)).norm.norm D.norm)
  rintro ⟨U,i,j⟩
  change ‖pair (i,j) U‖ ≤ ‖pair (0,0) U‖ * (w i * w j)
  simp only [pair,norm_mul,Complex.norm_conj]
  exact (mul_le_mul (h U i) (h U j) (norm_nonneg _) ((norm_nonneg _).trans (h U i))).trans_eq
    (by ring)

private theorem basis_bound (a : Scale s) (i j : ℕ) (g : ℂ → ℂ)
    (hg : MapsTo g (ball (0:ℂ) 1) (ball 0 1)) :
    ‖evaluate s (basis i j ∘ g)‖ ≤ alpha*(1*π) := by
  refine (control a ?_).2
  intro z m
  have t := (mem_ball_zero_iff.mp (hg m)).le
  simp only [comp_apply,basis,norm_mul,norm_pow,Complex.norm_conj]
  simpa only [one_mul] using mul_le_mul (pow_le_one₀ (norm_nonneg _) t (n:=i))
    (pow_le_one₀ (norm_nonneg _) t (n:=j)) (by positivity) zero_le_one

private theorem every_incoming (a : Scale s) :
    Summable (fun p : Edge × (ℕ × ℕ) ↦ incoming s p.1 p.2) := by
  let shuffle : Edge × (ℕ × ℕ) → Turn × (↑components × (ℕ × ℕ)) :=
    fun p ↦ (p.1.2,p.1.1,p.2)
  have inj : Injective shuffle := by
    rintro ⟨⟨U,v⟩,x⟩ ⟨⟨V,w⟩,y⟩ h
    simpa [shuffle,and_comm,and_assoc,and_left_comm] using h
  have G := summable_mul_of_summable_norm
    (discount_sum (by decide : 3 ≤ 4)).summable.norm (all_pairs.mul_right (alpha*(1*π))).norm
  apply Summable.of_norm_bounded (G.comp_injective inj)
  rintro ⟨⟨U,v⟩,i,j⟩
  change ‖incoming s (U,v) (i,j)‖ ≤ discount 4 v * (‖pair (i,j) U‖ * (alpha*(1*π)))
  rw [incoming,norm_mul,Complex.norm_real,Real.norm_of_nonneg (nn _ _),norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (basis_bound a i j _ (maps a v)) (norm_nonneg _)) (nn _ _)

/-- Absolute convergence over components and both Taylor indices at once. -/
public theorem absolute_product (a : Scale s) :
    Summable (fun p : ↑components × (ℕ × ℕ) ↦ delta s p.1 p.2) := by
  have P : Summable (fun p : ↑components × (ℕ × ℕ) ↦ term s p.1 p.2) := by
    apply Summable.of_norm_bounded (all_pairs.mul_right (alpha*(1*π)))
    rintro ⟨U,i,j⟩
    rw [term,norm_mul]
    exact mul_le_mul_of_nonneg_left (basis_bound a i j id (mapsTo_id _)) (norm_nonneg _)
  apply P.sub
  let b := fun p : ↑components × (ℕ × ℕ) ↦ before s p.1 p.2
  apply ((distinct.prodMap (@injective_id (ℕ × ℕ))).summable_iff (f:=b) ?_).mp
  · apply (every_incoming a).congr
    intro p
    simp only [b,comp_apply,Prod.map,before,distinct.extend_apply,id_eq]
  · rintro ⟨U,x⟩ h
    have n : U ∉ range target := by
      rintro ⟨e,he⟩
      exact h ⟨(e,x),Prod.ext he rfl⟩
    change before s U x = 0
    rw [before,Function.extend_apply' _ _ _ n]
    rfl

/-- The signed correction for all higher periods as a single unconditional sum. -/
public theorem absolute_tail :
    HasSum (fun p : (ℕ × ℕ) × ↑components ↦ tailCell p.1 p.2)
      ((volume.real attracting:ℂ)-start) := by
  have b : Summable (fun p : (ℕ × ℕ) × ↑components ↦ tailCell p.1 p.2) := by
    apply Summable.of_norm_bounded (absolute_product scale_four_thirds).prod_symm.norm
    rintro ⟨x,U⟩
    simp only [tailCell,Prod.swap_prod_mk]
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  rw [← tail_pairs.tsum_eq,← b.tsum_prod]
  exact b.hasSum

end Quadratic.Reciprocal.Fold.Average.Windows
end
end MandelbrotArea.Periods.RadialSum.Affine
