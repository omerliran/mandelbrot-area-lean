module

public import MandelbrotArea.RescaleWeightedGain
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# A fixed window around a record with a quadratic weight
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}
open Contacts Margins

public theorem weighted_backward (s : c ∈ exceptional) (y : ¬Ample c) (m : ℕ)
    (p : 1 ≤ A) (v : 0 < δ) :
    ∀ᶠ n in atTop, WeightedLow c A (n+m+1) →
      proximity c (n-1) < (1+δ)*proximity c (n+m) := by
  induction m generalizing A δ with
  | zero => exact (weighted_quiet s y p v).mono (fun _ h l ↦ from_gain s.2 (h l))
  | succ m ih =>
    have e := half_pos v
    obtain ⟨ε,K,w,k,h⟩ := lower_after_gain s e m
    let β := min ε (δ/2/(1+δ/2))
    have b : 0 < β := lt_min w (by positivity)
    have o : (1+δ/2)*(1+β) ≤ 1+δ := by
      have r : (1+δ/2)*β ≤ δ/2 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
      linarith only [r]
    obtain ⟨N,t⟩ := eventually_atTop.mp (ih p b)
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,eventually_gt_atTop m,
      backward s y (m+1) (weighted_factor p k) e] with n a j l u
    intro L
    have g := t (n+1) (by omega)
    rw [Nat.add_sub_cancel,show n+1+m=n+m.succ by omega] at g
    have r : proximity c n < (1+ε)*proximity c (n+m.succ) :=
      (g L).trans_le (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (min_le_left _ _)) (proximity_pos s.2 _).le)
    have d : proximity c (n-1) < (1+δ/2)*proximity c n := by
      rcases lt_or_ge (gain c n) (δ/2) with q|q
      · exact from_gain s.2 q
      exact (u (L.away s p (h j l q r.le))).trans_le (mul_le_mul_of_nonneg_left
        (proximity_mono c (by omega)) (by positivity))
    refine d.trans_le ((mul_le_mul_of_nonneg_left (g L).le (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right o (proximity_pos s.2 _).le

/-- The forward side uses the level labels of infinitely renormalizable
parameters. The backward side does not require renormalizability. -/
public theorem weighted_window (s : InfiniteReturns c) (g : ¬Ample c)
    (a : 1 ≤ A) (p : 0 < δ) (m k : ℕ) :
    ∀ᶠ n in atTop, WeightedLow c A (n+1) →
      ∀ i, n ≤ i+m → i ≤ n+k → gain c i < δ := by
  have h : ∀ᶠ i : ℕ in atTop,
      ∀ j ∈ Finset.range (m+1), WeightedLow c A (i+j+1) → gain c i < δ := by
    apply (Finset.eventually_all _).mpr
    intro j _
    have e := s.exceptional_mem
    filter_upwards [weighted_backward e g j a p] with i f l
    rw [gain,sub_lt_iff_lt_add,div_lt_iff₀ (proximity_pos e.2 _),add_comm δ]
    exact (f l).trans_le (mul_le_mul_of_nonneg_left (proximity_mono c (by omega)) (by positivity))
  obtain ⟨N,t⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+m),weighted_forward s g a p k] with n r v
  intro u i X Y
  rcases le_or_gt n i with q|q
  · exact v u i q Y
  have f := t i (by omega) (n-i) (Finset.mem_range.mpr (by omega))
  rw [show i+(n-i)=n by omega] at f
  exact f u

public theorem weighted_window_coverage (s : InfiniteReturns c)
    (a : 1 ≤ A) (p : 0 < δ) (m k : ℕ)
    (u : ∃ᶠ n in atTop, WeightedLow c A (n+1) ∧
      ∃ i, n ≤ i+m ∧ i ≤ n+k ∧ δ ≤ gain c i) : Ample c := by
  by_contra g
  obtain ⟨_,⟨h,i,j,l,w⟩,t⟩ := (u.and_eventually (weighted_window s g a p m k)).exists
  exact w.not_gt (t h i j l)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
