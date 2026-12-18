module

public import MandelbrotArea.ReciprocalStep
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact coefficient sums along a univalent critical orbit
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

/-- Univalence of the terminal composition entails it for every prefix. -/
public structure Chain (a : ℂ) (n : ℕ) (f : ℂ → ℂ) : Prop where
  initial : Sheet f
  point : f 0 = a
  terminal : InjOn ((quad a)^[n] ∘ f) disk

@[expose] public def chart (a : ℂ) (f : ℂ → ℂ) (i : ℕ) := (quad a)^[i] ∘ f
@[expose] public def coeff (a : ℂ) (i : ℕ) := dyn a i / (2 * critical i a)
@[expose] public def moment (a : ℂ) (m j : ℕ) := ∑ i ∈ Finset.range j, coeff a i ^ m

public lemma chart_step (a : ℂ) (f : ℂ → ℂ) (i : ℕ) :
    chart a f (i+1) = quad a ∘ chart a f i := by
  funext z; simp only [chart,comp_apply,iterate_succ_apply']

namespace Chain
variable (h : Chain a n f)
include h

public theorem sheet (b : i ≤ n) : Sheet (chart a f i) := by
  refine ⟨fun z p ↦ (iterate_entire a i (f z) (mem_univ _)).comp (h.initial.analytic _ p),?_⟩
  intro x hx y hy e
  apply h.terminal hx hy
  obtain ⟨m,r⟩ := Nat.exists_eq_add_of_le b
  rw [r,add_comm,comp_apply,comp_apply,iterate_add_apply,iterate_add_apply]
  exact congrArg ((quad a)^[m]) e

public lemma origin (i : ℕ) : chart a f i 0 = critical i a := by
  rw [chart,comp_apply,h.point,critical_eq]

public lemma slope (i : ℕ) : deriv (chart a f i) 0 = dyn a i * deriv f 0 := by
  rw [chart,deriv_comp _ (iterate_entire a i _ (mem_univ _)).differentiableAt
    (h.initial.analytic _ Charts.center_mem).differentiableAt,h.point,(state a a i).2.deriv]
  rfl

public lemma no_zero (b : i < n) : critical i a ≠ 0 := by
  have l := (h.sheet b).regular
  intro e
  rw [h.slope,dyn_succ,e,mul_zero,zero_mul,zero_mul] at l
  exact l rfl

public lemma record (b : i ≤ n) :
    first (chart a f i) = first f - moment a 1 i * deriv f 0 ∧
    second (chart a f i) = second f + moment a 2 i * deriv f 0 ^ 2 := by
  induction i with
  | zero => simp [chart,moment]
  | succ i ih =>
    have l := Nat.le_of_succ_le b
    obtain ⟨x,y⟩ := ih l
    have t := h.sheet b
    rw [chart_step] at t
    have v := (h.sheet l).increments t (by rw [h.origin]; exact h.no_zero b)
    rw [h.slope,h.origin,x,y] at v
    rw [chart_step,v.1,v.2]
    simp only [moment,Finset.sum_range_succ,coeff,pow_one]
    constructor <;> ring

public theorem bounds (d : i ≤ n) (e : j ≤ n) :
    ‖moment a 1 i - moment a 1 j‖ * ‖deriv f 0‖ ≤ 4 ∧
    ‖moment a 2 i - moment a 2 j‖ * ‖deriv f 0‖^2 ≤ 2 := by
  have l := (h.sheet d).norm_first
  have k := (h.sheet e).norm_first
  have t := (h.sheet d).norm_second
  have y := (h.sheet e).norm_second
  constructor
  · rw [← norm_mul,show (moment a 1 i - moment a 1 j)*deriv f 0 =
      first (chart a f j) - first (chart a f i) by rw [(h.record d).1,(h.record e).1];ring]
    exact (norm_sub_le _ _).trans (by linarith only [l,k])
  rw [← norm_pow,← norm_mul,show (moment a 2 i - moment a 2 j)*deriv f 0^2 =
    second (chart a f i) - second (chart a f j) by rw [(h.record d).2,(h.record e).2];ring]
  exact (norm_sub_le _ _).trans (by linarith only [t,y])

end Chain

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
