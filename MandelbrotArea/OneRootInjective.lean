module

public import MandelbrotArea.OneRoot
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
A maximum principle proof of injectivity on a lower sublevel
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

namespace OneRoot
variable (s : OneRoot U F L a)
include s

public lemma difference (p : x ∈ U) (q : y ∈ U) (e : F x = F y)
    (h : AnalyticOnNhd ℂ G (closure U)) (u : ∀ z ∈ closure U, ‖G z‖ ≤ B) (n : ℕ) :
    ‖G x-G y‖ ≤ 2*B*(2*‖F x‖/L)^n := by
  induction n generalizing B G with
  | zero =>
    rw [pow_zero,mul_one]
    exact (norm_sub_le _ _).trans (by
      linarith only [u _ (subset_closure p),u _ (subset_closure q)])
  | succ n ih =>
    obtain ⟨g,b,v,f⟩ := s.divide h u
    have k : G x-G y = F x * (g x-g y) := by
      rw [mul_sub,← f _ (subset_closure p),e,← f _ (subset_closure q)]
      ring
    rw [k,norm_mul,pow_succ]
    exact (mul_le_mul_of_nonneg_left (ih b v) (norm_nonneg _)).trans_eq (by ring)

public theorem equal (p : x ∈ U) (q : y ∈ U) (e : F x = F y) (u : ‖F x‖ < L/2) :
    x = y := by
  obtain ⟨B,b⟩ := isBounded_iff_forall_norm_le.mp s.bounded.closure
  have t := s.positive
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*‖F x‖/L by positivity) ((div_lt_one t).mpr (by linarith only [u]))
  have f (n : ℕ) : ‖x-y‖ ≤ 2*B*(2*‖F x‖/L)^n := s.difference (G:=id) p q e (fun _ _ ↦ analyticAt_id) b n
  have d := le_of_tendsto_of_tendsto tendsto_const_nhds (l.const_mul (2*B)) (Eventually.of_forall f)
  rw [mul_zero] at d
  exact sub_eq_zero.mp (norm_eq_zero.mp (d.antisymm (norm_nonneg _)))

public theorem exists_preimage (u : y ∈ ball (0:ℂ) (L/2)) : y ∈ F '' U := by
  apply s.reaches s.mem
  rw [s.root,zero_sub,norm_neg]
  linarith only [mem_ball_zero_iff.mp u]

public theorem injective :
    InjOn F (U ∩ F ⁻¹' ball 0 (L/2)) :=
  fun _ u _ v e ↦ s.equal u.1 v.1 e (mem_ball_zero_iff.mp u.2)

end OneRoot

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
