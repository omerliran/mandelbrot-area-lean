module

public import MandelbrotArea.RescaleVisits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Arbitrarily many small visits in the last half of the orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts
variable {J : Finset ℕ}

public theorem fold_half (s : c ∉ attracting) (p : 0 < r) (e : ‖critical n c‖ < r)
    (a : 2*m < J.card) (u : ∀ i ∈ J, Folds.Encounter c c n r i) :
    ∃ I : Finset ℕ, m < I.card ∧ ∀ i ∈ I, n/2 ≤ i ∧ i < n ∧
      ‖critical i c‖ < (2*bufferFactor)^(m+1)*r := by
  classical
  let T := J.filter fun i ↦ n/2 ≤ i
  by_cases b : m < T.card
  · refine ⟨T,b,?_⟩
    intro i z
    obtain ⟨q,k⟩ := Finset.mem_filter.mp z
    have g := (u i q).early
    exact ⟨k,g.1,g.2.trans_le (le_mul_of_one_le_left p.le
      (one_le_pow₀ (by linarith only [buffer_large])))⟩
  let F := fun i ↦ n-(i+1)
  have l : m < (J \ T).card := by
    have h := Finset.card_le_card_sdiff_add_card (s:=J) (t:=T)
    omega
  have t (i) (h : i ∈ J \ T) : i ∈ J ∧ i < n/2 := by
    obtain ⟨x,y⟩ := Finset.mem_sdiff.mp h
    exact ⟨x,lt_of_not_ge (fun g ↦ y (Finset.mem_filter.mpr ⟨x,g⟩))⟩
  have j : InjOn F ↑(J \ T) := by
    intro i h k d eq
    have x := (t i h).2
    have y := (t k d).2
    unfold F at eq
    omega
  have d : m < ((J \ T).image F).card := by rwa [Finset.card_image_iff.mpr j]
  apply visits s p e d
  intro i h
  obtain ⟨k,w,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨v,z⟩ := t k w
  unfold F
  refine ⟨by omega,by omega,?_⟩
  rw [show n-(n-(k+1)+1) = k by omega]
  exact u k v

/-- The number of earlier visits that must be tested is arbitrary.
Only times in the last half need to be counted. -/
public theorem final_visits (p : 0 < δ) (m : ℕ) :
    ∃ K : ℝ, 1 < K ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → ¬Ample c → 0 < A →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
        ∃ I : Finset ℕ, m < I.card ∧ ∀ i ∈ I, n/2 ≤ i ∧ i < n ∧
          ‖critical i c‖ < K*‖critical n c‖ := by
  obtain ⟨T,t,u⟩ := folds p (2*m)
  have b : 1 < T+1 := by linarith only [t]
  have l : 1 ≤ (2*bufferFactor)^(m+1) := one_le_pow₀ (by linarith only [buffer_large])
  refine ⟨(2*bufferFactor)^(m+1)*(T+1),
    b.trans_le (le_mul_of_one_le_left (zero_le_one.trans b.le) l),?_⟩
  intro c A s d a
  filter_upwards [u s d a] with n h
  intro x y
  obtain ⟨J,f,g⟩ := h x y
  have k := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have w := lt_mul_of_one_lt_left k b
  simp only [mul_assoc]
  apply fold_half s (k.trans w) w f
  intro i j
  obtain ⟨l,U,o,m,v,r⟩ := g i j
  exact ⟨l,U,o,m,v,r.mono_right (ball_subset_ball (by linarith only [k]))⟩

/-- A bound on the visit count in the second half suffices along
any unbounded sequence with fixed gain and bounded derivative. -/
public theorem final_visits_coverage (p : 0 < δ) (m : ℕ) :
    ∃ K : ℝ, 1 < K ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → 0 < A →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧
        ∀ I : Finset ℕ, (∀ i ∈ I, n/2 ≤ i ∧ i < n ∧
          ‖critical i c‖ < K*‖critical n c‖) → I.card ≤ m) → Ample c := by
  obtain ⟨K,b,h⟩ := final_visits p m
  refine ⟨K,b,?_⟩
  intro c A s a f
  by_contra d
  obtain ⟨_,⟨v,u,w⟩,y⟩ := (f.and_eventually (h s d a)).exists
  obtain ⟨I,j,z⟩ := y v u
  exact j.not_ge (w I z)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
