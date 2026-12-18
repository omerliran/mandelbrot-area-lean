module

public import MandelbrotArea.DiskJetIdentity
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
# Order and validity past the first return endpoint
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

open Ramified.Landing
variable {p : ℕ}

public lemma pull_separate (y : Signs σ) (h : valid σ j t) (l : i < j) :
    pull σ i t ≠ pull σ j t := by
  induction i generalizing j with
  | zero =>
    obtain _|j := j
    · omega
    exact (pull_ne y (h j (by omega))).symm
  | succ i ih =>
    obtain _|j := j
    · omega
    intro m
    apply ih (j:=j) (fun r v ↦ h r (by omega)) (by omega)
    rw [pull_eq y (h i (by omega)),pull_eq y (h j (by omega)),m]

public lemma order_to_left (y : Signs σ) (h : ∀ x < a, valid σ j x)
    (l : i < j) (d : t < a) (v : s < a) (g : pull σ i t < pull σ j t) :
    pull σ i s < pull σ j s := by
  by_contra! b
  have k := (pull_continuous σ j).sub (pull_continuous σ i)
  obtain ⟨x,w,f⟩ := intermediate_value_uIcc (a:=s) (b:=t) k.continuousOn
    (show (0:ℝ) ∈ uIcc _ _ from mem_uIcc.mpr (.inl ⟨sub_nonpos.mpr b,sub_nonneg.mpr g.le⟩))
  exact pull_separate y (h x (w.2.trans_lt (max_lt v d))) l (sub_eq_zero.mp f).symm

public lemma prefix_sign (u : Row t p) (w : Row t q) (l : p ≤ q) (m : i < p-1) :
    word w.record.root q i = word u.record.root p i := by
  rw [match_word w (by omega),match_word u m]
  obtain ⟨k,b⟩ := Nat.dvd_sub (rows_dvd u w l) (dvd_refl p)
  simp only [word,show q-(i+1)=p-(i+1)+p*k by omega,
    repeated_sign u (show 0 < p-(i+1) by omega) (by omega)]

public lemma prefix_pull (u : Row t p) (w : Row t q) (l : p ≤ q) (m : i < p) (s : ℝ) :
    pull (word w.record.root q) i s = pull (word u.record.root p) i s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pull,prefix_sign u w l (show i < p-1 by omega),ih (by omega)]

/-- The first 2p-1 radicands for any higher level are strictly
positive for all parameters to the left of the period p center. -/
public theorem twice_valid (u : Row t p) (w : Row t q) (l : p ≤ q)
    (m : n < 2*p) (d : n ≤ q) :
    ∀ x < u.record.root, valid (word w.record.root q) n x := by
  induction n with
  | zero => exact fun _ _ i b ↦ (Nat.not_lt_zero i b).elim
  | succ n ih =>
    have a := ih (by omega) (by omega)
    intro x b i g
    rcases (Nat.le_of_lt_succ g).eq_or_lt with e|e
    · subst i
      by_cases v : n < p
      · rw [prefix_pull u w l v]
        exact full u.record.hit b n v
      have p₀ := u.pos
      have z : ¬p ∣ n+1 := by
        intro y
        have k := Nat.le_of_dvd (by omega : 0 < n+1-p) (Nat.dvd_sub y (dvd_refl p))
        omega
      have h : p-1 < n := by omega
      have y := order_to_left (word_signs w.record.root q) a h u.record.leg.lt b (by
        rw [match_pull w (by omega),match_pull w (by omega)]
        exact mark_order u w l (by omega) (by omega)
          (by rw [Nat.sub_add_cancel p₀]) z)
      exact (a x b _ h).trans y
    exact a x b i e

end Radical

end
end MandelbrotArea.Rigidity.Segment
