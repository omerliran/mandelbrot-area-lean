module

public import MandelbrotArea.ThirdResidues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An absolutely convergent value on the unit circle

The function used here is the normalized generating series for
values of an integer polynomial on the nonnegative lattice.
The norm estimate holds on the entire closed disk.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel


open PolynomialGrid
variable {ι : Type} {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

@[expose] public def mono (q : MvPolynomial ι ℤ) (z : ℂ) (x : ι → ℕ) : ℂ :=
  z^(evalZ q x).toNat * (coefficient q x:ℂ)

@[expose] public def phi (q : MvPolynomial ι ℤ) (z : ℂ) := ∑' x, mono q z x

public theorem bounded {q : MvPolynomial ι ℤ} (h : Summable (coefficient q))
    {z : ℂ} (w : ‖z‖ ≤ 1) : Summable (mono q z) := by
  apply h.norm.of_norm_bounded
  intro x
  rw [mono,norm_mul,norm_pow,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) w)

variable [DecidableEq ι] [Fintype ι]

public theorem absolute (h : Summable (PolynomialGrid.weight p i)) :
    Summable (coefficient (form p i)) := by
  have u := (damping_sum (scaled h.hasSum).summable).comp_injective (stretch_inj i)
  rw [← sections.symm.summable_iff,summable_prod_of_nonneg]
  · constructor
    · intro x
      simp_rw [reciprocal]
      exact (power_two _).summable.div_const _
    · refine (u.mul_left (π^4/96+π^2)).of_nonneg_of_le ?_ ?_
      · intro x
        refine tsum_nonneg fun k ↦ ?_
        rw [reciprocal]
        exact div_nonneg (sq_nonneg _) (damping_pos _ _ _).le
      · intro x
        simp_rw [reciprocal]
        rw [tsum_div_const,comp_apply,mul_one_div]
        exact div_le_div_of_nonneg_right (full_bound _) (damping_pos _ _ _).le
  · rintro ⟨x,k⟩
    rw [Pi.zero_apply,reciprocal]
    exact div_nonneg (sq_nonneg _) (damping_pos _ _ _).le

public lemma row (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) :
    HasSum (fun k ↦ (pick * mono (form p i) root (sections.symm (x,k))).re)
      (π^4/108 * PolynomialGrid.weight (code p) i (stretch i x)) := by
  have t := (sieve (evalZ p (stretch i x))).div_const (damping (code p) i (stretch i x))
  have e : (if evalZ p (stretch i x)=0 then π^4/108 else 0) /
      damping (code p) i (stretch i x) =
      π^4/108 * PolynomialGrid.weight (code p) i (stretch i x) := by
    simp only [damping,PolynomialGrid.weight,scale]
    split_ifs with g l <;> simp_all [div_eq_mul_inv]
  rw [e] at t
  refine t.congr_fun fun k ↦ ?_
  have y := reciprocal p i x k
  rw [comp_apply] at y
  rw [mono,← mul_assoc,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,
    extract,y,mul_div_assoc]

public theorem main (h : HasSum (PolynomialGrid.weight p i) S)
    (u : ∀ x, evalZ p x = 0 → x i % 3 = 0) :
    (pick * phi (form p i) root).re = π^4/108 * S := by
  have l := (bounded (absolute h.summable) root_norm.le).mul_left pick
  rw [phi,← tsum_mul_left,Complex.re_tsum l,← sections.symm.tsum_eq]
  have b := (Complex.hasSum_re l.hasSum).summable.comp_injective sections.symm.injective
  refine b.tsum_prod.trans ?_
  exact (tsum_congr (fun x ↦ (row p i x).tsum_eq)).trans
    ((third_slots h u).mul_left (π^4/108)).tsum_eq

end
end MandelbrotArea.CubicTwist
