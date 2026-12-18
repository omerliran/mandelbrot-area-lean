module

public import MandelbrotArea.KneadingWords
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage from the return periods and sign data alone

The equivalences apply to all real parameters, without any assumption
that a specified parameter belongs to a return window. An infinite
list of signs also suffices on its own.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

variable {b : ℕ → ℕ}

public lemma Word.agree (s : Word b x) (t : Word b y) (i : ℕ) : Agree x y (periods b i) := by
  induction i with
  | zero =>
    intro k p l
    change k ≤ 1 at l
    rw [show k=1 by omega]
    exact mul_pos_of_neg_of_neg s.starts t.starts
  | succ i ih =>
    let a := periods b i
    have l : 0 < a := (Nat.succ_pos 0).trans_le
      ((increasing b).monotone (Nat.zero_le i))
    intro n p u
    by_cases v : n ≤ a
    · exact ih _ p v
    change n ≤ a*(b i+2) at u
    let k := n/a
    let j := n%a
    have m : j < a := Nat.mod_lt n l
    have e : j+a*k=n := Nat.mod_add_div n a
    rw [← e]
    rcases j.eq_zero_or_pos with z|w
    · rw [z,zero_add]
      rw [z,zero_add] at e
      have r : 2 ≤ k := by
        by_contra! o
        have g := Nat.mul_le_mul_left a (show k ≤ 1 by omega)
        rw [mul_one,e] at g
        exact v g
      have h : k ≤ b i+2 := Nat.le_of_mul_le_mul_left (e.trans_le u) l
      have e₁ : 0 < Q x (a*k)*(-Q x a) := by
        rw [mul_neg,neg_pos]; exact s.tail i k r h
      have e₂ : 0 < (-Q y a)*Q y (a*k) := by
        rw [mul_comm,mul_neg,neg_pos]; exact t.tail i k r h
      exact pos_trans (pos_trans e₁ (by rw [neg_mul_neg]; exact ih _ l le_rfl)) e₂
    exact pos_trans (s.copy i j w m k) (pos_trans (ih j w m.le) (pos_swap (t.copy i j w m k)))

public theorem Word.same (s : Word b x) (t : Word b y) : Same x y :=
  fun i p ↦ s.agree t i i p ((increasing b).id_le i)

public theorem Word.pattern (s : Word b x) : Pattern b (x:ℂ) := by
  obtain ⟨v,h,_⟩ := real_model s.long
  have e : v=x := unique h ((levels h).word.same s)
  exact e ▸ h

public theorem equivalent :
    (Levels b x ↔ Word b x) ∧ (Word b x ↔ Pattern b (x:ℂ)) :=
  ⟨⟨Levels.word,fun s ↦ levels s.pattern⟩,⟨Word.pattern,fun s ↦ (levels s).word⟩⟩

public theorem exact (v : ∀ i, 64 ≤ b i) : ∃! x, Levels b x := by
  obtain ⟨x,h,_⟩ := real_model v
  exact ⟨x,levels h,fun _ t ↦ Complex.ofReal_injective (t.word.pattern.unique h)⟩

public theorem coverage (s : Levels b x) :
    (x:ℂ) ∈ exceptional ∧ PrimitiveInfinite x ∧ Ample x :=
  s.word.pattern.coverage

public theorem components_at (s : Levels b x) :
    ∃ C : ℕ → ↑components, Injective C ∧ ∀ j, period (C j) = periods b j ∧
      dist (x:ℂ) (central (C j)).val ^ 2 * π ≤ 40 * volume.real (C j).val :=
  s.word.pattern.components

public theorem criterion (v : ∀ j, 64 ≤ b j)
    (r : ∀ j, HasLevel (x:ℂ) (periods b (j+1)))
    (u : ∀ j k : ℕ, 2 ≤ k → k < b j + 2 →
      Q x (periods b j*k) * Q x (periods b j) < 0) : Ample x :=
  (coverage (x:=x) (b:=b) ⟨v,r,u⟩).2.2

public theorem cylinder (s : Word b x) (j : ℕ)
    (h : Agree x y (periods b (j+1) + periods b j)) :
    ∃ C : ↑components, period C = periods b j ∧
      dist (y:ℂ) (central C).val ^ 2 * π ≤ 40 * volume.real C.val := by
  have a := s.pattern
  obtain ⟨T,l,m,t⟩ := a.realizes
  refine ⟨(T.good j).component,(T.good j).period_eq.trans (Nest.periods_eq l m j),?_⟩
  rw [(T.good j).central_eq]
  apply (T.good j).area_bound
  apply force (T.good j) (Nest.box_mem t j) (m:=b j)
  · rw [Nest.periods_eq l m]; exact row a j
  · rw [Nest.periods_eq l m]; exact row a (j+1)
  rw [Nest.periods_eq l m,show b j + 3 = b j + 2 + 1 by omega,Nat.mul_succ]
  exact h

end
end MandelbrotArea.Periods.Renorm.Kneading
