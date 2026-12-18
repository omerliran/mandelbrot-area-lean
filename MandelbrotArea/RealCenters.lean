module

public import MandelbrotArea.CloseReturns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact real centers of every period

Each real critical polynomial after the first is positive at -2.
At a negative zero of its predecessor it is negative. Taking the
leftmost zero gives a strictly decreasing sequence of centers.
-/

open Set Metric Filter

namespace MandelbrotArea.Periods
noncomputable section

private def P (n : ℕ) (x : ℝ) := (critical n (x:ℂ)).re

private lemma real_P (n : ℕ) (x : ℝ) : critical n (x:ℂ) = (P n x : ℂ) := by
  have r : (critical n (x:ℂ)).im = 0 := by
    induction n with
    | zero => simp [critical]
    | succ n ih => simp [critical,pow_two,ih]
  exact Complex.ext rfl (by simpa using r)

private lemma P_succ (n : ℕ) (x : ℝ) : P (n+1) x = P n x ^ 2 + x := by
  apply Complex.ofReal_injective
  rw [← real_P]
  simp only [critical, real_P n x, Complex.ofReal_add, Complex.ofReal_pow]

private lemma left_value (n : ℕ) : P (n+1) (-2) = 2 := by
  induction n with
  | zero => norm_num [P_succ,P,critical]
  | succ n ih => rw [P_succ (n+1),ih]; norm_num

private lemma leftmost (n : ℕ) :
    ∃ a ∈ Ioo (-2:ℝ) 0, P (n+1) a = 0 ∧
      (∀ i < n+1, P i a ≠ 0) ∧ (∀ t ∈ Ico (-2:ℝ) a, ∀ i ≤ n+1, P i t ≠ 0) := by
  induction n with
  | zero =>
    refine ⟨-1, by constructor <;> norm_num, by norm_num [P_succ,P,critical], ?_, ?_⟩
    · intro i hi
      have e : i = 0 := by omega
      simp [e,P,critical]
    · intro t ht i hi
      interval_cases i
      · change t ≠ 0
        linarith [ht.2]
      · rw [P_succ]
        change t^2+t ≠ 0
        nlinarith [ht.2]
  | succ n ih =>
    obtain ⟨a,ha,e,_,before⟩ := ih
    have cont : Continuous (P (n+2)) :=
      Complex.continuous_re.comp ((critical_entire _).continuous.comp Complex.continuous_ofReal)
    have neg : P (n+2) a < 0 := by
      rw [P_succ (n+1),e]
      simpa using ha.2
    have pos : 0 < P (n+2) (-2) := by rw [left_value]; norm_num
    obtain ⟨u,hu,h0⟩ := intermediate_value_Icc' ha.1.le cont.continuousOn
      (show (0:ℝ) ∈ Icc (P (n+2) a) (P (n+2) (-2)) from ⟨neg.le,pos.le⟩)
    obtain ⟨b,⟨hb,hz⟩,least⟩ := (isCompact_Icc.inter_right
      (isClosed_eq cont (continuous_const (y := 0)))).exists_isLeast ⟨u,hu,h0⟩
    change P (n+2) b = 0 at hz
    have l : -2 < b := hb.1.lt_of_ne fun eq ↦ pos.ne' (eq.symm ▸ hz)
    have r : b < a := hb.2.lt_of_ne fun eq ↦ neg.ne (eq ▸ hz)
    refine ⟨b,⟨l,r.trans ha.2⟩,hz,fun i h ↦ before b ⟨l.le,r⟩ i (by omega),?_⟩
    intro t ht i hi
    rcases lt_or_eq_of_le hi with h | h
    · exact before t ⟨ht.1,ht.2.trans r⟩ i (by omega)
    · subst i
      exact fun he ↦ ht.2.not_ge (least ⟨⟨ht.1,(ht.2.trans r).le⟩,he⟩)

public theorem real_center (n : ℕ) :
    ∃ x : ℝ, critical n (x:ℂ) = 0 ∧ ∀ i < n, critical i (x:ℂ) ≠ 0 := by
  cases n with
  | zero => exact ⟨0,by simp [critical],by simp⟩
  | succ n =>
    obtain ⟨a,_,e,before,_⟩ := leftmost n
    exact ⟨a,by rw [real_P,e,Complex.ofReal_zero],fun i hi ↦ by
      rw [real_P]; exact Complex.ofReal_ne_zero.mpr (before i hi)⟩

end
end MandelbrotArea.Periods
