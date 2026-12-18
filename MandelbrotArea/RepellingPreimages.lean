module

public import MandelbrotArea.OppositeCycle
public import MandelbrotArea.LogarithmicLift
public import MandelbrotArea.LittleFilled
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Preimages at a repelling periodic point

A disk missing every preimage of zero would omit two fixed values
under every iterate, contrary to the exponential growth at its center.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}


public lemma regular_landing (a : c ∉ centers) (e : point c z n = 0) :
    mulAt c z n ≠ 0 := by
  have h (i : ℕ) (l : i < n) : point c z i ≠ 0 := by
    intro t
    obtain ⟨j,k⟩ := Nat.exists_eq_add_of_le l
    have s : n = j+1+i := by omega
    unfold point at t
    rw [s,point,iterate_add_apply,t,zero_start] at e
    exact a ⟨j,e⟩
  suffices ∀ i ≤ n, mulAt c z i ≠ 0 from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ ↦ one_ne_zero
  | succ j ih =>
    intro l
    rw [mulAt_step]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (h j l)) (ih (Nat.le_of_succ_le l))

public theorem Base.preimage (h : Base c q) (l : 0 < r) :
    ∃ z ∈ ball (-c) r, ∃ n, point c z n = 0 ∧ mulAt c z n ≠ 0 := by
  by_contra! b
  have o (z) (hz : z ∈ ball (-c) r) (n : ℕ) : (quad c)^[n] z ≠ 0 :=
    fun e ↦ regular_landing h.no_center e (b _ hz _ e)
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq (-c) (by decide : 0 < 2)
  have v : y ≠ 0 := fun w ↦ h.nonzero (by simp [w] at e; exact e)
  let B := 1056 * ‖-c/y‖ * (|Real.log ‖-c/y‖| + 12)
  obtain ⟨N,f⟩ := pow_unbounded_of_one_lt (B * ‖y‖ / r) h.repels
  have a : IsPeriodicPt (quad c) q (-c) := h.fixed
  have t := (state c (-c) q).2.iterate (-c) a N
  rw [← iterate_mul] at t
  let F := fun z ↦ (quad c)^[q*N] z / y
  have s : AnalyticOnNhd ℂ F (ball (-c) r) :=
    fun z _ ↦ (iterate_entire c _ z (mem_univ _)).div_const
  have k := Schottky.schottky s l (fun z hz ↦ div_ne_zero (o _ hz _) v) (by
    intro z hz w
    have u : (quad c)^[q*N] z = y := (div_eq_one_iff_eq v).mp w
    exact o _ hz (q*N+1) (by rw [iterate_succ_apply',u,quad,e,neg_add_cancel]))
  have w : F (-c) = -c/y := congrArg (· / y) (a.mul_const N).eq
  rw [w,show deriv F (-c) = _ from (t.div_const y).deriv,norm_div,norm_pow,
    ← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr v),mul_comm r] at k
  exact (div_lt_iff₀ l).mp f |>.not_ge k

end
end MandelbrotArea.Periods.Renorm.Landing
