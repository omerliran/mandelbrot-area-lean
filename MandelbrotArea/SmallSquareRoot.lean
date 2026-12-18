module

public import MandelbrotArea.SilentAlgebra
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuing a square root in small steps

A quadratic contraction produces the branch near one from
polynomials. This keeps the moment identities under control
without assuming global continuity of a chosen square root.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

public lemma small_root (z : ℂ) (u : ‖z‖ ≤ 1/4) :
    ∃ w : ℂ, (1+w)^2 = 1+z ∧ ‖w‖ ≤ 1/4 := by
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq (1+z) (by decide : 0 < 2)
  have t : ∃ w : ℂ, w^2 = 1+z ∧ 0 ≤ w.re :=
    (le_total 0 y.re).elim (fun h ↦ ⟨y,e,h⟩)
      (fun l ↦ ⟨-y,by rwa [neg_sq],by simpa using l⟩)
  obtain ⟨a,b,c⟩ := t
  have l : 1 ≤ ‖a+1‖ := by
    have h := Complex.re_le_norm (a+1)
    rw [Complex.add_re,Complex.one_re] at h
    linarith
  refine ⟨a-1,by rwa [add_sub_cancel],?_⟩
  have h : (a-1)*(a+1) = z := by linear_combination b
  refine (le_mul_of_one_le_right (norm_nonneg _) l).trans ?_
  rw [← norm_mul,h]
  exact u

private def poly (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (z - (poly z n)^2) * (1/2)

private lemma poly_bound (v : ‖z‖ ≤ 1/4) (n : ℕ) : ‖poly z n‖ ≤ 1/2 := by
  induction n with
  | zero => norm_num [poly]
  | succ n ih =>
    rw [poly,norm_mul,norm_div,norm_one,Complex.norm_ofNat]
    have k := norm_sub_le z ((poly z n)^2)
    rw [norm_pow] at k
    nlinarith [norm_nonneg (poly z n)]

private lemma poly_limit (v : ‖z‖ ≤ 1/4) (e : (1+w)^2 = 1+z) (u : ‖w‖ ≤ 1/4) :
    Tendsto (poly z) atTop (𝓝 w) := by
  have d (n : ℕ) : ‖poly z n-w‖ ≤ (1/2:ℝ)^n := by
    induction n with
    | zero => rw [poly,zero_sub,norm_neg,pow_zero]; linarith
    | succ n ih =>
      rw [show poly z (n+1)-w = (poly z n-w)*(-(poly z n+w))*(1/2) by
        rw [poly]; linear_combination -e/2,norm_mul,norm_mul,norm_neg,norm_div,norm_one,
        Complex.norm_ofNat,pow_succ]
      have l : ‖poly z n+w‖ ≤ 1 := by linarith [norm_add_le (poly z n) w,poly_bound v n]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) l).trans ih) (by norm_num)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) d
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

public theorem Good.root (h : Good x f) (l : ∀ i, ‖f i‖ ≤ 1/4) :
    ∃ g : ℕ → ℂ, Good x g ∧ ∀ i, (g i)^2 = 1+f i ∧ ‖g i-1‖ ≤ 1/4 := by
  choose w e u using fun i ↦ small_root _ (l i)
  have k (n : ℕ) : Good x (fun i ↦ poly (f i) n) := by
    induction n with
    | zero => exact Good.const _ _
    | succ n ih => exact (h.sub (ih.pow 2)).mul (Good.const _ (1/2))
  have t : Good x w := Good.limit k (fun i ↦ poly_limit (l i) (e i) (u i))
    (fun n i ↦ poly_bound (l i) n)
  exact ⟨fun i ↦ 1+w i,(Good.const _ _).add t,
    fun i ↦ ⟨e i,by simpa only [add_sub_cancel_left] using u i⟩⟩

end
end MandelbrotArea.Periods.SummableOrbit
