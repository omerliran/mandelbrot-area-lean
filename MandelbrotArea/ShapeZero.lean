module

public import MandelbrotArea.ShapeMargin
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
Recovering hyperbolic centers from scaled critical returns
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

@[expose] public def returnValue (H : ↑components) (k : ℕ) (s : ℂ) :=
  phase H (lift H s) ((quad (lift H s))^[period H*k] 0)

public lemma zero_analytic (H : ↑components) (k : ℕ) (s : ℂ) :
    AnalyticAt ℂ (returnValue H k) s := by
  have g (i : ℕ) : AnalyticAt ℂ (fun t ↦ (quad (lift H t))^[i] 0) s := by
    induction i with
    | zero => exact analyticAt_const
    | succ i ih =>
      simp only [iterate_succ_apply']
      exact (ih.pow 2).add (lift_analytic H s)
  exact ((dyn_analytic _ _).comp (lift_analytic H s)).mul (g _)

public lemma zero_approx (u : Blocks H (n+1) L ε) (v : ‖a‖ ≤ L) :
    ‖returnValue H (n+1) a - critical n a‖ ≤ ε := by
  have k : ‖project H (lift H a)‖ ≤ L := by rwa [project_lift]
  have h : phase H (lift H a) 0 = 0 := mul_zero _
  have m := u.approx _ k 0 (by rw [h,norm_zero]; exact (norm_nonneg _).trans v) (n+1) le_rfl
  rwa [project_lift,h,zero_start] at m

public lemma label_of_return (p : 0 < k) (r : (quad x)^[k] 0 = 0)
    (a : ∀ i, 0 < i → i < k → (quad x)^[i] 0 ≠ 0) :
    ∃ G : ↑components, period G = k ∧ (central G).val = x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [zero_start] at r
  obtain ⟨G,rfl,h⟩ := LocalSize.hit r
  have b := period_pos G
  refine ⟨G,le_antisymm (Nat.le_of_dvd (Nat.succ_pos _) h) (le_of_not_gt fun e ↦
    a _ b e ?_),rfl⟩
  conv_lhs => rw [← Nat.sub_add_cancel b,zero_start]
  exact (central_hit _).hit

public theorem label (u : Blocks H k L ε) (p : 0 < k) (v : ‖a‖ ≤ L)
    (e : ∀ j, 0 < j → j < k → ε < ‖(quad a)^[j] 0‖)
    (r : returnValue H k a = 0) :
    ∃ G : ↑components, period G = period H*k ∧ (central G).val = lift H a := by
  have q : ‖project H (lift H a)‖ ≤ L := by rwa [project_lift]
  have h : phase H (lift H a) 0 = 0 := mul_zero _
  have l : ‖phase H (lift H a) 0‖ ≤ L := by
    rw [h,norm_zero]; exact (norm_nonneg _).trans v
  refine label_of_return (Nat.mul_pos (period_pos H) p)
    ((mul_eq_zero.mp r).resolve_left (u.regular _ q)) (fun _ ↦ u.exclude q l ?_)
  rw [project_lift,h]
  simpa only [sub_zero] using e

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
