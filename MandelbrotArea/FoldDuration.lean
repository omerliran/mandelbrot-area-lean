module

public import MandelbrotArea.ReturnClock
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
# An unconditional separation bound at periods through (m + 1) 4^m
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

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

/-- A general restriction on two simultaneous failures. The first parameter
of the clock is independent of the number of encounters. -/
public theorem Defect.long (d : Defect a n i L m) (v : FirstHit a n)
    (s : NoShort a n) (p : 64 + 6*(k:ℝ) ≤ L) : (m+1)*(k+1) ≤ n := by
  have h : Real.log 4 ≤ L := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),p,
      Nat.cast_nonneg (α:=ℝ) k]
  have b : 64*(6:ℝ)^k ≤ Real.exp L := by
    rw [← Real.log_le_iff_le_exp (by positivity : (0:ℝ)<64*6^k),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64),p,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6))
        (Nat.cast_nonneg (α:=ℝ) k),Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨J,t,u⟩ := d.many
  apply (Nat.mul_le_mul_right (k+1) t).trans
  apply elapsed (all_subset (centers_subset (show a ∈ centers from ⟨n,v.hit⟩))) s
  intro j x
  have o := d.1
  obtain ⟨q,y⟩ := (u j x).early
  refine ⟨by omega,?_⟩
  rw [le_div_iff₀ (by positivity)]
  linarith only [d.tiny v h,mul_le_mul_of_nonneg_right b (norm_nonneg (critical i a)),
    mul_lt_mul_of_pos_right y (show (0:ℝ)<6^k by positivity)]

public theorem by_period (v : FirstHit a n) (s : NoShort a n) (p : n ≤ (m+1)*4^m) :
    Choice a n (64+6*(4:ℝ)^m) m := by
  intro i t
  by_contra! u
  have d : Defect a n i (64+6*(4:ℝ)^m) m := ⟨t,u⟩
  have k := d.long v s (k:=4^m) (by push_cast; exact le_rfl)
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (4^m)) (Nat.succ_pos m)).not_ge (k.trans p)

@[expose] public def universalCost : ℝ := 10^114 + 8*gapCost 4096

public lemma universal_pos : 0 < universalCost := by
  unfold universalCost
  have p := gapCost_pos 4096
  positivity

public lemma cost_period (m : ℕ) :
    Preimages.cost (128*factorCost (64+6*(4:ℝ)^m) m) ≤ universalCost*4^m := by
  have w : 1 ≤ (4:ℝ)^m := one_le_pow₀ (by norm_num)
  have t : loss m = 4*(4:ℝ)^m := by
    rw [loss,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [Preimages.cost,factorCost,t,universalCost]
  linarith only [w,mul_le_mul_of_nonneg_left w (gapCost_pos 4096).le]

public theorem clock_spacing (o : 0 < R) (w : clear a R n) (u : critical n a = 0)
    (z : critical n b = 0) (e : b ≠ a) (p : n ≤ (m+1)*4^m) :
    R ≤ universalCost*4^m * dist b a := by
  have v : FirstHit a n := ⟨u,w _ (mem_ball_self o)⟩
  have t : NoShort a n := by
    obtain ⟨H,rfl,l⟩ := Sublevel.exact_center v
    have k := before H (Dirichlet.center_in H)
    rwa [l,Nat.add_sub_cancel] at k
  apply (separation o w u z e (by positivity) (by_period v t p)).trans
  exact mul_le_mul_of_nonneg_right (cost_period m) dist_nonneg

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
