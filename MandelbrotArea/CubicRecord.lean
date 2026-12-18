module

public import MandelbrotArea.CubicRoot
public import MandelbrotArea.PeriodicCopies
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
# Frequent comparisons against the whole past

For an infinitely renormalizable parameter there are arbitrarily late
indices where the dynamical derivative is within a universal factor of
its smallest previous modulus. This controls all possible remainders.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

@[expose] public def Low (c : ℂ) (C : ℝ) (n : ℕ) :=
  ∀ i ≤ n, ‖dyn c n‖ ≤ C * ‖dyn c i‖

public lemma Low.bounded (v : Low c C n) : ‖dyn c n‖ ≤ C := by
  simpa only [show dyn c 0 = 1 from rfl,norm_one,mul_one] using v 0 (Nat.zero_le _)

public theorem frequent_low :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c, InfiniteReturns c → ∃ᶠ n : ℕ in atTop, Low c C n := by
  obtain ⟨K,h,w⟩ := derivative_copies
  let C := max 1 K
  have j : 1 ≤ C := le_max_left _ _
  refine ⟨C,j,fun c s ↦ frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨m,_,a⟩ := (Finset.range (N+1)).exists_min_image (fun i ↦ ‖dyn c i‖)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨n,l,u⟩ := frequently_atTop.mp (w c s m) N
  rw [norm_inv,norm_inv,← one_div,← one_div,← mul_div_assoc,mul_one,
    div_lt_div_iff₀ (norm_pos_iff.mpr (s.nonzero m)) (norm_pos_iff.mpr (s.nonzero n)),
    one_mul] at u
  obtain ⟨i,r,b⟩ := (Finset.range (n+1)).exists_min_image (fun i ↦ ‖dyn c i‖)
    ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have p := Finset.mem_range.mp r
  by_cases v : N ≤ i
  · refine ⟨i,v,fun t d ↦ ?_⟩
    exact (b t (Finset.mem_range.mpr (by omega))).trans (le_mul_of_one_le_left
      (norm_nonneg _) j)
  refine ⟨n,l,fun t d ↦ u.le.trans ?_⟩
  exact mul_le_mul (le_max_right _ _) ((a i (Finset.mem_range.mpr (by omega))).trans
    (b t (Finset.mem_range.mpr (by omega)))) (norm_nonneg _) (one_pos.trans_le j).le

@[expose] public def Room (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) :=
  period H ≤ n ∧ SeparatedAt c H n (scaleFactor C n * dist c (central H).val)

public lemma Room.inside (a : 1 ≤ C) (s : c ∉ attracting) (H : ↑components) (n : ℕ) :
    dist c (central H).val < scaleFactor C n * dist c (central H).val :=
  lt_mul_of_one_lt_left (center_dist_pos s H) (scale_pos a n)

public lemma Room.lower (u : Room c C n H) (a : 1 ≤ C) (s : c ∉ attracting)
    (v : Low c C n) (j : i < period H) :
    ‖dyn c n‖ ≤ C * Real.exp 1 * ‖dyn (central H) i‖ := by
  have h := one_pos.trans_le a
  have t := (v i (j.le.trans u.1))
  have p := center_dist_pos s H
  let d := dist c (central H).val
  let R := scaleFactor C n*d-d
  have w : d < R := by
    have z := mul_le_mul_of_nonneg_right (scale_large a n) p.le
    unfold R d
    linarith only [z,p]
  by_cases b : ‖dyn (central H) i‖ ≤ C
  · have y := spread_one a n
    have m : ball (central H).val R ⊆ ball c (scaleFactor C n*d) := by
      intro x l
      have z := mem_ball.mp l
      rw [mem_ball]
      apply (dist_triangle x (central H).val c).trans_lt
      rw [dist_comm _ c]
      unfold R d at *
      linarith only [z]
    have k := compare_modulus (f:=fun z ↦ dyn z i) (p.trans w)
      (show 0 < 2*((i:ℝ)+1)^3 by positivity) y
      (fun z _ ↦ dyn_analytic z i) (fun _ r ↦ u.2.shorter s u.1 (m r) j)
      ((mul_le_mul_of_nonneg_left b (by positivity)).trans (shorter_price a (j.le.trans u.1)))
      (z:=c) (mem_ball.mpr w) (by
        rw [dist_comm]
        change 2 * Real.log (spread C n)*d ≤ scaleFactor C n*d-d-d
        linarith only [mul_le_mul_of_nonneg_right (scale_cost a n) (show 0 ≤ d from p.le)])
    rw [mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left k h.le)
  have y : 1 ≤ C * Real.exp 1 := one_le_mul_of_one_le_of_one_le a
    (Real.one_le_exp (by norm_num))
  exact v.bounded.trans ((le_of_not_ge b).trans (le_mul_of_one_le_left (norm_nonneg _) y))

end
end MandelbrotArea.Periods.Renorm.Visits
