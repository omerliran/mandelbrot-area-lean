module

public import MandelbrotArea.RescaleMotionDeform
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
# Scaling one return to an entire map with critical value given by the model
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

namespace Motion
variable {S D : Set ℂ}

open Powers

@[expose] public def lift (c : ℂ) (n : ℕ) (x : ℂ) :=
  dyn c n * (quad c)^[n] (x / (dyn c n)^2 + c) - model n c

public lemma analytic (c : ℂ) (n : ℕ) (x : ℂ) : AnalyticAt ℂ (lift c n) x := by
  have a (i : ℕ) : AnalyticAt ℂ (fun z ↦ (quad c)^[i] (z / (dyn c n)^2 + c)) x := by
    induction i with
    | zero => simp only [iterate_zero,id_eq,div_eq_mul_inv]
              exact (analyticAt_id.mul analyticAt_const).add analyticAt_const
    | succ i ih =>
      simp only [iterate_succ_apply']
      exact (ih.pow 2).add analyticAt_const
  exact (analyticAt_const.mul (a n)).sub analyticAt_const

public lemma action (p : dyn c n ≠ 0) :
    Semiconj (fun z ↦ dyn c n * z) ((quad c)^[n+1]) (fun z ↦ lift c n (z^2) + model n c) := by
  intro z
  simp only [lift,iterate_succ_apply,quad,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 p),
    sub_add_cancel]

public lemma coordinates (p : dyn c n ≠ 0) (j : ℕ) :
    (fun z ↦ lift c n (z^2) + model n c)^[j+1] 0 = sample n j c := by
  have h := (action p).iterate_right (j+1) 0
  rw [mul_zero,← iterate_mul,Nat.mul_comm,← Powers.index_succ,zero_start] at h
  exact h.symm

public lemma confined (p : 0 < ‖dyn c n‖) (a : ∀ j, ‖sample n j c‖ ≤ 4) :
    c ∈ MandelbrotArea.M := by
  by_contra d
  obtain ⟨m,e⟩ := eventually_atTop.1 ((escape_large d).eventually
    (eventually_gt_atTop (4 / ‖dyn c n‖)))
  have w : m ≤ Powers.index n m := by
    unfold Powers.index
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have b := a m
  rw [sample,norm_mul] at b
  exact (div_lt_iff₀' p).mp (e _ w) |>.not_ge b

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
