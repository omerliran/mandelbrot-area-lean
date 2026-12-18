module

public import MandelbrotArea.ShapeExpansion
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
A parameter disk avoiding all competing critical relations through a given period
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def baseRadius (n : ℕ) := 1/(64*5^n : ℝ)

public lemma baseRadius_pos (n : ℕ) : 0 < baseRadius n := by unfold baseRadius; positivity

public lemma movement (h : a ∈ M) (v : Expands a n) (b : x ∈ ball a (8*baseRadius n))
    (l : i ≤ n) :
    ‖x-a‖ ≤ ‖critical i x-critical i a‖ ∧
    ‖critical i x-critical i a‖ ≤ 2*5^i*‖x-a‖ := by
  have d : 2*5^n * ‖x-a‖ ≤ 1/4 := by
    rw [mem_ball,dist_eq_norm,baseRadius,← mul_div_assoc,lt_div_iff₀ (by positivity)] at b
    linarith only [b]
  induction i with
  | zero => simp only [critical,id_eq,pow_zero,mul_one]; constructor <;> linarith [norm_nonneg (x-a)]
  | succ i ih =>
    obtain ⟨u,w⟩ := ih (Nat.le_of_succ_le l)
    let t := critical i x - critical i a
    let s := critical i x + critical i a
    have f := pow_le_pow_right₀ (show (1:ℝ) ≤ 5 by norm_num) (Nat.le_of_succ_le l)
    have g : ‖t‖ ≤ 1/4 := by
      unfold t; linarith only [d,w,mul_le_mul_of_nonneg_right f (norm_nonneg (x-a))]
    have j : s - 2*critical i a = t := by unfold s t; ring
    have j₁ := norm_sub_norm_le s (2*critical i a)
    rw [j,norm_mul,Complex.norm_two] at j₁
    have j₂ := norm_sub_norm_le (2*critical i a) s
    rw [norm_sub_rev,j,norm_mul,Complex.norm_two] at j₂
    have q : 2 ≤ ‖s‖ := by linarith only [j₂,g,v i l]
    have p : ‖s‖ ≤ 17/4 := by linarith only [j₁,g,critical_bound h i]
    rw [show critical (i+1) x-critical (i+1) a = s*t+(x-a) by
      rw [critical]; unfold s t; ring]
    constructor
    · have e := norm_sub_norm_le (s*t) (-(x-a))
      rw [sub_neg_eq_add,norm_neg,norm_mul] at e
      change ‖x-a‖ ≤ ‖t‖ at u
      linarith only [e,u,mul_le_mul_of_nonneg_right q (norm_nonneg t)]
    · apply (norm_add_le _ _).trans
      rw [norm_mul,pow_succ]
      change ‖t‖ ≤ 2*5^i*‖x-a‖ at w
      have e := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n:=i))
        (norm_nonneg (x-a))
      linarith only [w,e,mul_le_mul_of_nonneg_right p (norm_nonneg t),norm_nonneg (x-a)]

public theorem isolated (v : Expands (central H).val (period H-1)) :
    Window H (baseRadius (period H-1)) := by
  have t := (central_hit H).hit
  have m := component_sub H (Dirichlet.center_in H)
  refine ⟨mem_ball_self (mul_pos (by norm_num) (baseRadius_pos _)),?_,t,?_⟩
  · intro x b i l e
    have q := (movement m v b l.le).2
    rw [e,zero_sub,norm_neg] at q
    rw [mem_ball,dist_eq_norm,baseRadius,← mul_div_assoc,lt_div_iff₀ (by positivity)] at b
    have f := pow_le_pow_right₀ (show (1:ℝ) ≤ 5 by norm_num) l.le
    linarith only [q,v _ l,b,mul_le_mul_of_nonneg_right f (norm_nonneg (x-(central H).val))]
  intro x b e
  have q := (movement m v b le_rfl).1
  rw [e,t,sub_zero,norm_zero] at q
  exact sub_eq_zero.mp (norm_eq_zero.mp (q.antisymm (norm_nonneg _)))

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
