module

public import MandelbrotArea.ContactMoments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite power-sum bound on the closed disk

The argument telescopes the square modulus of a partial geometric sum.
It applies to arbitrary multiplicities and to points inside the circle.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


@[expose] public def drift (z : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, z^(i+1)

public lemma drift_step (z : ℂ) (n : ℕ) :
    drift z (n+1) = z * (1 + drift z n) := by
  unfold drift
  rw [Finset.sum_range_succ',mul_add,mul_one,Finset.mul_sum,add_comm,pow_one]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _

public lemma drift_one (n : ℕ) : drift 1 n = n := by simp [drift]

public lemma sq_step (z : ℂ) :
    ‖1+z‖^2 = ‖z‖^2 + (1+2*z.re) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im]
  ring

public lemma fejer (u : ‖z‖ ≤ 1) (n : ℕ) :
    ‖1+drift z n‖^2 ≤ ∑ j ∈ Finset.range (n+1), (1+2*(drift z j).re) := by
  induction n with
  | zero => simp [drift]
  | succ n ih =>
    rw [Finset.sum_range_succ,sq_step]
    apply add_le_add_left
    apply le_trans _ ih
    rw [drift_step,norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) u) _

variable {ι : Type} {S : Finset ι} {t : ι → ℂ}

public lemma total_drift (v : ∀ i < m, ‖∑ x ∈ S, t x ^ (i+1)‖ ≤ 1/4) (j : ℕ) (d : j ≤ m) :
    ∑ x ∈ S, (drift (t x) j).re ≤ (j:ℝ)/4 := by
  unfold drift
  rw [← Complex.re_sum,Finset.sum_comm]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.range j) (g:=fun _ ↦ (1:ℝ)/4)
    (fun i h ↦ v i ((Finset.mem_range.mp h).trans_le d))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

public theorem large_power (u : ∀ x ∈ S, ‖t x‖ ≤ 1) {a : ι} (b : a ∈ S) (d : t a = 1) :
    ∃ i < 4*S.card, 1/4 < ‖∑ x ∈ S, t x ^ (i+1)‖ := by
  by_contra! v
  let M := 4*S.card
  have p := Finset.card_pos.mpr ⟨a,b⟩
  have w : M-1+1 = M := by unfold M; omega
  have r : 0 < (S.card:ℝ) := by exact_mod_cast p
  have h := (Finset.single_le_sum (s:=S)
    (f:=fun x ↦ ‖1+drift (t x) (M-1)‖^2) (fun _ _ ↦ sq_nonneg _) b).trans
    (Finset.sum_le_sum fun x hx ↦ fejer (u x hx) (M-1))
  rw [d,drift_one,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),w,Finset.sum_comm] at h
  have y : (1+((M-1:ℕ):ℝ)) = M := by exact_mod_cast (show 1+(M-1) = M by omega)
  rw [y] at h
  have l := h.trans (Finset.sum_le_sum (g:=fun _ ↦ (S.card:ℝ)+(M:ℝ)/2) (by
    intro i hi
    have e : i ≤ M := (Finset.mem_range.mp hi).le
    have k : (i:ℝ) ≤ M := by exact_mod_cast e
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum]
    linarith only [k,total_drift v i e]))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at l
  unfold M at l
  push_cast at l
  nlinarith only [l,sq_pos_of_pos r]

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
