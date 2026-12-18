module

public import MandelbrotArea.RescaleProductWindow
public import MandelbrotArea.CriticalRecurrence
public import MandelbrotArea.PeriodCosts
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
# Critical returns dominate every fixed multiple of the inverse fourth power
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

open Ramified.Landing.FullPull.Gap

public lemma growth_after (s : c ∈ exceptional) (u : n ≤ i)
    (h : ‖dyn c n‖ < ε*4^n) : ‖dyn c i‖ < ε*4^i := by
  induction i, u using Nat.le_induction with
  | base => exact h
  | succ i _ t =>
    rw [critical_step,pow_succ]
    linarith only [t,mul_le_mul_of_nonneg_right (critical_bound s.1 i) (norm_nonneg (dyn c i))]

public lemma below_four (s : InfiniteReturns c) (p : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ‖dyn c i‖ < ε*4^i := by
  have u := s.exceptional_mem
  obtain ⟨j,t⟩ := (often s p).exists
  have y : ‖dyn c (j+1)‖ < ε*4^(j+1) := by
    rw [critical_step,pow_succ]
    have e := (Dirichlet.estimates u.1 j).1
    linarith only [mul_le_mul_of_nonneg_left e (norm_nonneg (critical j c)),
      mul_lt_mul_of_pos_right t (by positivity : (0:ℝ) < 4^j),mul_pos p (by positivity : (0:ℝ) < 4^j)]
  exact (eventually_ge_atTop (j+1)).mono fun _ h ↦ growth_after u h y

public theorem growth_width (s : InfiniteReturns c) (y : 0 < η) (t : η < 1) (q : 0 < K) :
    ∀ᶠ i : ℕ in atTop, ∀ {n : ℕ} {b : ℝ}, Guided c n i b η → K < 4^i*b := by
  let S := Univalent.stretch (1-η)
  have u : 0 < S := one_pos.trans_le (stretch_one y t)
  let ε := η^3/(512*S*K)
  have p : 0 < ε := by unfold ε; positivity
  filter_upwards [below_four s p] with i L
  intro n b g
  have w : η^3 ≤ 512*S*b*‖dyn c i‖ := by
    have o := g.lower
    rw [critical_step] at o
    unfold S
    linarith only [o,mul_le_mul_of_nonneg_right g.size (norm_nonneg (dyn c i))]
  have V : η^3 < 512*S*b*(ε*4^i) :=
    w.trans_lt (mul_lt_mul_of_pos_left L (mul_pos (by positivity) g.pos))
  have J : 512*S*K*ε = η^3 := by unfold ε; rw [mul_div_cancel₀ _ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 512*S*ε by positivity)
  linarith only [J,V]

/-- The allowed m can depend on the chosen return. The constant K can be
arbitrarily large, independently of the loss factor. -/
public theorem four_growth (s : InfiniteReturns c) (f : ¬Ample c)
    (p : 0 < δ) (y : 0 < η) (t : η < 1) (q : 0 < K) :
    ∀ᶠ i : ℕ in atTop, ∀ {n m : ℕ} {b : ℝ}, Guided c n i b η →
      4^m*b ≤ K → proximity c i < (1+δ)*proximity c (i+1+m) := by
  filter_upwards [four_window s.exceptional_mem f p y t q,growth_width s y t q] with i h W
  intro n m b g e
  have l : m ≤ i := by
    by_contra! a
    exact (W g).not_ge ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) a.le) g.pos.le).trans e)
  exact h g l e

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
