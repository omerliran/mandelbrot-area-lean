module

public import MandelbrotArea.RadialSumIndependent
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Moving one divisibility profile by an independent large prime
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

/-- Adjust a residue at q² while retaining all tests up to depth n prime to q. -/
public lemma adjust (h : q.Prime) (j n m : ℕ) :
    ∃ a : ℕ, n ≤ a ∧ a ≡ j [MOD q^2] ∧
      ∀ d, 0 < d → d ≤ n → ¬ q ∣ d → a ≡ m [MOD d] := by
  let T := (Finset.Icc 1 n).filter fun d ↦ ¬ q ∣ d
  let R := ∏ d ∈ T, d
  have u : 0 < R := Finset.prod_pos fun d e ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp e).1).1
  have t : q.Coprime R := Nat.coprime_prod_right_iff.mpr fun d e ↦
    h.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp e).2
  obtain ⟨c,i,l⟩ := Nat.chineseRemainder (t.pow_left 2) j m
  let B := (q^2*R)*n
  have b : n ≤ B := Nat.le_mul_of_pos_left n (Nat.mul_pos (pow_pos h.pos _) u)
  have e : B ≡ 0 [MOD q^2] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have v : B ≡ 0 [MOD R] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨c+B,b.trans (Nat.le_add_left _ _),by simpa using i.add e,?_⟩
  intro d a y w
  have r : d ∣ R := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨a,y⟩,w⟩ : d ∈ T)
  exact Nat.ModEq.of_dvd r (by simpa using l.add v)

public lemma moved (h : q.Prime) (b : j < q) (v : m ≡ q-j [MOD q^2]) (a : i < q) :
    (q ∣ m+i ↔ i = j) ∧ ¬ q^2 ∣ m+i := by
  have t : q ∣ q^2 := by rw [pow_two]; exact dvd_mul_right _ _
  have y : m+j ≡ q [MOD q^2] := by
    simpa only [Nat.sub_add_cancel b.le] using v.add_right j
  have k := (y.dvd_iff t).mpr (dvd_refl _)
  have u : q ∣ m+i ↔ i = j := by
    refine ⟨fun d ↦ ?_,fun e ↦ e.symm ▸ k⟩
    have g : m+i ≡ m+j [MOD q] :=
      (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr k).symm
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl m) g).eq_of_lt_of_lt a b
  refine ⟨u,fun e ↦ ?_⟩
  have d := u.mp (dvd_trans t e)
  subst i
  have r := (y.dvd_iff (dvd_refl _)).mp e
  exact (lt_self_pow₀ h.one_lt (by decide : 1 < 2)).not_ge (Nat.le_of_dvd h.pos r)

public lemma retain (h : q.Prime) (b : ¬ q^2 ∣ i) (v : ¬ q^2 ∣ j)
    (k : q ∣ i ↔ q ∣ j) (t : ∀ d, d ∣ p → ¬q ∣ d → (d ∣ i ↔ d ∣ j)) : p ∣ i ↔ p ∣ j := by
  by_cases y : q ∣ p
  · obtain ⟨d,rfl⟩ := y
    by_cases r : q ∣ d
    · have u : q^2 ∣ q*d := by rw [pow_two]; exact Nat.mul_dvd_mul_left _ r
      exact iff_of_false (fun e ↦ b (dvd_trans u e)) (fun e ↦ v (dvd_trans u e))
    have g := h.coprime_iff_not_dvd.mpr r
    have l := t d (dvd_mul_left _ _) r
    constructor <;> intro e
    · exact g.mul_dvd_of_dvd_of_dvd (k.mp (dvd_trans (dvd_mul_right _ _) e))
        (l.mp (dvd_trans (dvd_mul_left _ _) e))
    · exact g.mul_dvd_of_dvd_of_dvd (k.mpr (dvd_trans (dvd_mul_right _ _) e))
        (l.mpr (dvd_trans (dvd_mul_left _ _) e))
  · exact t p (dvd_refl _) y

variable {ι : Type} {J A : ι → ℕ}

public structure Attained (J A : ι → ℕ) : Prop where
  pos : ∀ i, 0 < A i
  track : ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
    ∀ i p, 0 < p → ∀ᶠ n in atTop, p ∣ M n + J i ↔ p ∣ A i

public theorem simple (J : ι → ℕ) : Attained J (fun i ↦ 1 + J i) := by
  refine ⟨fun i ↦ by omega,fun n ↦ n.factorial + 1,?_,?_⟩
  · exact tendsto_atTop_mono
      (fun n : ℕ ↦ (Nat.self_le_factorial _).trans (Nat.le_add_right n.factorial 1)) tendsto_id
  · intro i p h
    filter_upwards [eventually_ge_atTop p] with n t
    have y := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_factorial h t)
    simpa only [zero_add] using ((y.add_right 1).add_right (J i)).dvd_iff (dvd_refl _)

public theorem enlarge [DecidableEq ι] (h : Attained J A) (j : ι) (b : Injective J) (r : q.Prime)
    (s : ∀ i, J i < q) (v : ∀ i, A i < q) :
    Attained J (Function.update A j (A j * q)) := by
  obtain ⟨M,_,u⟩ := h.track
  choose F l t g using fun n ↦ adjust r (q-J j) n (M n)
  let B := Function.update A j (A j * q)
  have a (i) : ¬q ∣ A i := fun d ↦ (v i).not_ge (Nat.le_of_dvd (h.pos _) d)
  have c (i) : (q ∣ B i ↔ i = j) ∧ ¬ q^2 ∣ B i := by
    by_cases e : i = j
    · subst i
      rw [show B j = A j * q from Function.update_self ..]
      refine ⟨iff_of_true (dvd_mul_left _ _) rfl,fun d ↦ a j ?_⟩
      rw [pow_two] at d
      exact (Nat.mul_dvd_mul_iff_right r.pos).mp d
    · rw [show B i = A i from Function.update_of_ne e _ _]
      exact ⟨iff_of_false (a i) e,fun d ↦ a i (dvd_trans (by
        rw [pow_two]; exact dvd_mul_left _ _) d)⟩
  refine ⟨?_,F,tendsto_atTop_mono l tendsto_id,?_⟩
  · intro i
    by_cases e : i = j
    · rw [e,Function.update_self]
      exact Nat.mul_pos (h.pos _) r.pos
    · rw [Function.update_of_ne e]
      exact h.pos _
  intro i p y
  have d : ∀ᶠ n in atTop, ∀ k ∈ Icc 1 p, k ∣ M n + J i ↔ k ∣ A i :=
    (eventually_all_finite (finite_Icc _ _)).mpr fun k e ↦ u i k e.1
  filter_upwards [d,eventually_ge_atTop p] with n f o
  have z := moved r (s j) (t n) (s i)
  refine retain r z.2 (c i).2 ((z.1.trans b.eq_iff).trans (c i).1.symm) ?_
  intro k e d'
  have d₀ := Nat.pos_of_dvd_of_pos e y
  have d₁ := Nat.le_of_dvd y e
  have w := ((g n k d₀ (d₁.trans o) d').add_right (J i)).dvd_iff (dvd_refl _)
  refine (w.trans (f k ⟨d₀,d₁⟩)).trans ?_
  by_cases m : i = j
  · subst i
    rw [Function.update_self]
    exact ((r.coprime_iff_not_dvd.mpr d').symm.dvd_mul_right).symm
  · rw [Function.update_of_ne m]

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
