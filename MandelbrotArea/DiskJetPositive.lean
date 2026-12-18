module

public import MandelbrotArea.RadicalTail
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing the exceptional initial coefficients of a real analytic germ
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

variable {f g : ℝ → ℝ}

public lemma mono_jet (f : ℝ → ℝ) (n j : ℕ) :
    jet (fun s ↦ coeff f n * s^n) j = if n = j then jet f j else 0 := by
  rw [jet_scale (by fun_prop)]
  have e : coeff (fun x : ℝ ↦ x^n) j = if j = n then 1 else 0 := by
    unfold coeff
    rw [iteratedDeriv_fun_pow_zero]
    split
    · subst j
      exact div_self (by exact_mod_cast (Nat.factorial_pos n).ne')
    · simp
  by_cases m : n = j
  · subst j
    simp [jet,e,mul_comm]
  simp [jet,e,m,Ne.symm m]

public lemma remove_terms (h : AnalyticOnNhd ℝ f (Ico 0 a)) (p : 0 < a)
    (e : ∀ n ≥ m, 0 ≤ jet f n) :
    ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Ico 0 a) ∧ positiveJet g 0 ∧
      ∀ n ≥ m, jet g n = jet f n := by
  induction m generalizing f with
  | zero => exact ⟨f,h,positive_iff.mpr (fun n ↦ e n (Nat.zero_le _)),fun _ _ ↦ rfl⟩
  | succ m ih =>
    let k (s : ℝ) := f s - coeff f m * s^m
    have d : AnalyticOnNhd ℝ k (Ico 0 a) := fun x u ↦
      (h x u).sub (analyticAt_const.mul (analyticAt_id.pow _))
    have u (n : ℕ) : jet k n = jet f n - if m = n then jet f n else 0 :=
      (jet_sub (h 0 ⟨le_refl _,p⟩) (by fun_prop) n).trans (by rw [mono_jet])
    have l (n : ℕ) (v : m+1 ≤ n) : jet k n = jet f n := by
      rw [u,ite_eq_right (by omega),sub_zero]
    obtain ⟨g,r,b,j⟩ := ih d (by
      intro n v
      rcases v.eq_or_lt with w|w
      · rw [u,ite_eq_left w,sub_self]
      rw [l n w]
      exact e n w)
    exact ⟨g,r,b,fun n v ↦ (j n (by omega)).trans (l n v)⟩

public lemma term_bound (h : AnalyticOnNhd ℝ f (Ico 0 a))
    (p : positiveJet f 0) (v : s ∈ Ico 0 a) (n : ℕ) :
    |coeff f n| * s^n ≤ f s := by
  have l := v.1.trans_lt v.2
  have b : (0:ℝ) ∈ Ico 0 a := ⟨le_rfl,l⟩
  let k (x : ℝ) := f x - coeff f n * x^n
  have d : AnalyticOnNhd ℝ k (Ico 0 a) := fun x u ↦
    (h x u).sub (analyticAt_const.mul (analyticAt_id.pow _))
  have z : positiveJet k 0 := by
    apply positive_iff.mpr
    intro j
    unfold k
    rw [jet_sub (h 0 b) (by fun_prop),mono_jet]
    split
    · simp
    simpa using positive_iff.mp p j
  have q : 0 ≤ k 0 := by simpa [jet_zero] using positive_iff.mp z 0
  have r := q.trans (jet_monotone d z b v v.1)
  have y : 0 ≤ coeff f n := div_nonneg (p n) (by positivity)
  rw [abs_of_nonneg y]
  exact sub_nonneg.mp r

public lemma jet_bound (h : AnalyticOnNhd ℝ f (Ico 0 a)) (v : s ∈ Ico 0 a)
    (e : ∀ᶠ n in atTop, 0 ≤ jet f n) :
    ∃ M : ℝ, ∀ n, |coeff f n| * s^n ≤ M := by
  obtain ⟨m,y⟩ := eventually_atTop.mp e
  obtain ⟨g,b,hg,u⟩ := remove_terms h (v.1.trans_lt v.2) y
  let F (n : ℕ) := |coeff f n| * s^n
  obtain ⟨K,w⟩ := ((finite_Iio m).image F).bddAbove
  refine ⟨max K (g s),fun n ↦ ?_⟩
  rcases lt_or_ge n m with l|l
  · exact le_max_of_le_left (w (mem_image_of_mem F l))
  have k : coeff g n = coeff f n := mul_left_cancel₀
    (show (4:ℝ)^n ≠ 0 by positivity) (u n l)
  rw [← k]
  exact le_max_of_le_right (term_bound b hg v n)

public theorem one_sign_bound (h : AnalyticOnNhd ℝ f (Ico 0 a)) (v : s ∈ Ico 0 a)
    (e : (∀ᶠ n in atTop, 0 ≤ jet f n) ∨ (∀ᶠ n in atTop, jet f n ≤ 0)) :
    ∃ M : ℝ, ∀ n, |coeff f n| * s^n ≤ M := by
  rcases e with e|e
  · exact jet_bound h v e
  let k (x : ℝ) := (-1)*f x
  have d := h 0 (show (0:ℝ) ∈ Ico 0 a from ⟨le_rfl,v.1.trans_lt v.2⟩)
  have y : AnalyticOnNhd ℝ k (Ico 0 a) := fun x w ↦ analyticAt_const.mul (h x w)
  obtain ⟨M,l⟩ := jet_bound y v (e.mono (by
    intro n b
    unfold k
    rw [jet_scale d,neg_one_mul]
    exact neg_nonneg.mpr b))
  refine ⟨M,fun n ↦ ?_⟩
  have g : coeff k n = -coeff f n := by
    apply mul_left_cancel₀ (show (4:ℝ)^n ≠ 0 by positivity)
    unfold k
    rw [← jet,jet_scale d,jet]
    ring
  simpa only [g,abs_neg] using l n

end Radical

end
end MandelbrotArea.Rigidity.Segment
