module

public import MandelbrotArea.ShapeSequence
public import MandelbrotArea.GeometricPeriod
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
Selecting complete scaled components by a finite distance test on their centers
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

public lemma small_model (u : ‖a‖ ≤ 4) (f : ‖(quad a)^[k] 0‖ ≤ 3)
    (b : j ≤ k) : ‖(quad a)^[j] 0‖ ≤ 3 := by
  induction b with
  | refl => exact f
  | @step k h ih =>
    apply ih
    rw [iterate_succ_apply',quad] at f
    let z := (quad a)^[k] 0
    have g := norm_sub_norm_le (z^2) (-a)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at g
    unfold z at g
    nlinarith only [g,f,u]

public theorem selection (m : Step H 4 (1/4)) (b : Blocks H k 4 1)
    (u : period G = period H*k) :
    (central G).val ∈ boundedReturns H ↔ ‖project H (central G)‖ ≤ 4 := by
  refine ⟨fun t ↦ (inside_bound m t).1.trans (by norm_num),?_⟩
  intro v
  let a := (central G).val
  have e : (quad a)^[period H*k] 0 = 0 := by
    rw [← u,← Nat.sub_add_cancel (period_pos G),zero_start]
    exact (central_hit G).hit
  have q : IsPeriodicPt ((quad a)^[period H]) k 0 := by
    rw [IsPeriodicPt,← iterate_mul]; exact e
  have w (i : ℕ) (t : i ≤ k) :
      ‖sample H i a - (quad (project H a))^[i] 0‖ ≤ 1 := by
    have h := b.approx a v 0 (by simp [phase]) i t
    rwa [show phase H a 0 = 0 from mul_zero _] at h
  have l : ‖(quad (project H a))^[k] 0‖ ≤ 1 := by
    have h := w k le_rfl
    rwa [sample,e,phase,mul_zero,zero_sub,norm_neg] at h
  refine ⟨v,?_⟩
  intro i
  have g : (quad a)^[period H*(i%k)] 0 = (quad a)^[period H*i] 0 := by
    rw [iterate_mul,iterate_mul]; exact q.iterate_mod_apply i
  have p : 0 < k := Nat.pos_of_mul_pos_left ((period_pos G).trans_eq u)
  have y := (Nat.mod_lt i p).le
  change ‖sample H i a‖ ≤ 4
  rw [show sample H i a = sample H (i%k) a by rw [sample,sample,g]]
  exact (norm_le_norm_sub_add _ ((quad (project H a))^[i%k] 0)).trans
    ((add_le_add (w _ y) (small_model v (l.trans (by norm_num)) y)).trans (by norm_num))

public def selected (H : ↑components) (k : ℕ) : Finset (↑components) := by
  classical
  exact (Collar.block (period H*k)).filter (fun G ↦ ‖project H (central G)‖ ≤ 4)

public theorem mem_selected :
    G ∈ selected H k ↔ period G = period H*k ∧ dist (central G).val (central H).val * jac H ≤ 8 := by
  classical
  rw [selected,Finset.mem_filter,Collar.mem_block,project,norm_div,Complex.norm_two,distance]
  exact and_congr_right fun _ ↦ by constructor <;> intro e <;> linarith

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
