module

public import MandelbrotArea.TraceRescaling
public import MandelbrotArea.PartialFractions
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The order and the leading term of the rational trace at infinity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Bornology

@[expose] public def degreeOffset : ℕ → ℕ
  | 0 => 0
  | n+1 => degreeOffset n + degreeOffset n + 1

@[expose] public def reverseOrbit : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n+1, z => reverseOrbit n z ^ 2 + z ^ degreeOffset (n+1)

public lemma reverse_zero (i : ℕ) : reverseOrbit i 0 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [reverseOrbit,ih,degreeOffset,zero_pow (by omega),one_pow,add_zero]

public lemma reverse_analytic (i : ℕ) : AnalyticAt ℂ (reverseOrbit i) 0 := by
  induction i with
  | zero => exact analyticAt_const
  | succ i ih => exact (ih.fun_pow _).fun_add (analyticAt_id.fun_pow _)

public lemma reverse_eq (e : z ≠ 0) (n : ℕ) :
    reverseOrbit n z = z^(degreeOffset n + 1) * critical n z⁻¹ := by
  induction n with
  | zero => simp [reverseOrbit,degreeOffset,critical,e]
  | succ n ih =>
    rw [reverseOrbit,ih,critical,degreeOffset,pow_succ _ (degreeOffset n+degreeOffset n+1),
      pow_succ z (degreeOffset n+degreeOffset n),pow_add z (degreeOffset n) (degreeOffset n),
      pow_succ z (degreeOffset n)]
    field_simp

@[expose] public def reversed (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (2:ℂ)⁻¹ * z^degreeOffset n * (reverseOrbit n z)⁻¹ * reversed z n

public lemma reversed_at (n : ℕ) : AnalyticAt ℂ (fun z ↦ reversed z n) 0 := by
  induction n with
  | zero => exact analyticAt_const
  | succ i ih =>
    exact ((analyticAt_const.fun_mul (analyticAt_id.fun_pow _)).fun_mul
      ((reverse_analytic i).fun_inv (by rw [reverse_zero]; exact one_ne_zero))).fun_mul ih

public lemma reversed_eq (e : z ≠ 0) (n : ℕ) :
    reversed z n = (z⁻¹)^n * (dyn z⁻¹ n)⁻¹ := by
  induction n with
  | zero => simp [reversed,dyn,orbit]
  | succ n ih =>
    rw [reversed,reverse_eq e,ih,dyn_succ,mul_inv,mul_inv,mul_inv,
      pow_succ _ n,pow_succ _ (degreeOffset n)]
    field_simp

@[expose] public def leading (n : ℕ) (z : ℂ) := extract (n+1) (reversed z)

public lemma leading_zero (n : ℕ) : leading n 0 = -1 / (-2:ℂ)^(n+1) := by
  apply linear_extract rfl
  · simp [reversed,reverseOrbit,degreeOffset]
  intro j
  rw [reversed,degreeOffset,zero_pow (by omega)]
  ring

public lemma trace_limit (n : ℕ) :
    Tendsto (fun c ↦ c^(n+1) * trace (n+1) c) (cobounded ℂ) (𝓝 (-1 / (-2:ℂ)^(n+1))) := by
  have p : AnalyticAt ℂ (leading n) 0 :=
    extract_analytic (B:=reversed) (fun _ ↦ rfl) reversed_at _
  rw [← leading_zero]
  apply (p.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
  filter_upwards [far 0] with c e
  rw [comp_apply,leading,extract_off (d:=reversed c⁻¹) rfl (reversed_eq (inv_ne_zero e)),inv_inv]

public lemma decays (d : i ≤ n) :
    Tendsto (fun c ↦ c^i * trace (n+1) c) (cobounded ℂ) (𝓝 0) := by
  have t := (tendsto_inv₀_cobounded.pow (n+1-i)).mul (trace_limit n)
  rw [zero_pow (by omega),zero_mul] at t
  apply t.congr'
  filter_upwards [far 0] with c e
  rw [inv_pow,show c^(n+1) = c^(n+1-i)*c^i by rw [← pow_add,Nat.sub_add_cancel (by omega)],
    mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ e)]

end
end MandelbrotArea.Periods.Susceptibility
