module

public import MandelbrotArea.QuadTransferChain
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
# The residue sum differentiates the returning parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

namespace Chain
variable (h : Chain c n b)
include h

public lemma tangent (l : i ≤ n) :
    HasDerivAt (fun a ↦ dyn a i)
      (dyn c i * (mass b i - b i * deriv (critical i) c)) c := by
  induction i with
  | zero => simp [dyn,orbit,mass,critical,hasDerivAt_const]
  | succ i ih =>
    have d := (((critical_entire i c).hasDerivAt.const_mul 2).fun_mul (ih (by omega)))
    simp only [dyn_succ]
    apply d.congr_deriv
    have bnd := regular_point h.regular (show i ≤ n by omega)
    rw [mass,mass,Finset.sum_range_succ _ (i+1),param_succ,h.step i l]
    field_simp
    ring

public theorem variation :
    HasDerivAt (model n) (model n c * mass b n) c := by
  apply ((h.tangent le_rfl).fun_mul (critical_entire n c).hasDerivAt).congr_deriv
  have u := regular_point h.regular le_rfl
  rw [h.last,model]
  field_simp
  ring

public lemma model_ne : model n c ≠ 0 :=
  mul_ne_zero (regular_deriv h.regular (Nat.le_succ n)) (regular_point h.regular le_rfl)

public theorem stationary :
    deriv (model n) c = 0 ↔ mass b n = 0 := by
  rw [h.variation.deriv,mul_eq_zero,or_iff_right h.model_ne]

public lemma moment_next (l : i < n) :
    b i * critical i c =
    2 * (b (i+1) * critical (i+1) c - c * b (i+1)) + 1 := by
  have r := regular_point h.regular l.le
  rw [h.step i l,critical]
  field_simp
  ring

public lemma moment :
    (∑ i ∈ Finset.range n, b i * critical i c) + n + 2 = 2*c*mass b n := by
  let F (i : ℕ) := b i * critical i c
  have t : F n = 1 := by
    unfold F
    rw [h.last]
    have r := regular_point h.regular le_rfl
    field_simp
  have a : F 0 = b 0 * c := rfl
  have f (i : ℕ) (l : i ∈ Finset.range n) :
      F i = 2 * (F (i+1) - c*b (i+1)) + 1 := by
    have p := Finset.mem_range.mp l
    exact h.moment_next p
  have e := Finset.sum_congr rfl f
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at e
  have s := Finset.sum_range_sub F n
  rw [Finset.sum_sub_distrib,t,a] at s
  change (∑ i ∈ Finset.range n, F i) + n + 2 = 2*c*mass b n
  rw [mass,Finset.sum_range_succ']
  linear_combination -e - 2 * s

end Chain

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
