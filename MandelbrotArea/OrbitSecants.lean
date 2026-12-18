module

public import MandelbrotArea.ChartGap
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.LinearCombination

/-!
Two finite recursions on a pair of orbits. No parameter disk
is needed. If both orbits end at zero the propagation of their
difference is an exact secant identity.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c z : ℂ} {i n q : ℕ} {s t : ℕ → ℂ} {K η : ℝ}

@[expose] public def stateAt (c z : ℂ) (i : ℕ) := (quad c)^[i] z
@[expose] public def multiplierAt (c z : ℂ) (i : ℕ) := 2 * stateAt c z i
@[expose] public def middle (a c z : ℂ) (i : ℕ) := critical i a + stateAt c z i

@[expose] public def gain (s : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => s i * gain s i

@[expose] public def force (s : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => s i * force s i + 1

public lemma gain_state (c z : ℂ) (n : ℕ) :
    gain (multiplierAt c z) n = (orbit c z n).2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gain,ih,orbit,(state c z n).1]; rfl

public lemma gain_dyn (a : ℂ) (n : ℕ) : gain (multiplierAt a a) n = dyn a n :=
  gain_state _ _ _

public lemma force_critical (a : ℂ) (n : ℕ) :
    force (multiplierAt a a) n = deriv (critical n) a := by
  induction n with
  | zero => simp [force,critical]
  | succ n ih => rw [force,ih,param_succ,multiplierAt,stateAt,critical_eq]

public theorem difference (a c z : ℂ) (i : ℕ) :
    critical i a - stateAt c z i =
      (a-c) * force (middle a c z) i - gain (middle a c z) i * (z-c) := by
  induction i with
  | zero => simp only [critical,id_eq,stateAt,iterate_zero_apply,force,gain]; ring
  | succ i ih =>
    rw [show critical (i+1) a = (critical i a)^2 + a from rfl,
      show stateAt c z (i+1) = stateAt c z i ^ 2 + c by
        rw [stateAt,iterate_succ_apply']; rfl,
      force,gain,middle]
    linear_combination (critical i a + stateAt c z i) * ih

public theorem secant (h : critical n a = 0) (p : (quad c)^[n] z = 0) :
    dist c a * ‖force (middle a c z) n‖ = ‖gain (middle a c z) n‖ * ‖c-z‖ := by
  have k := difference a c z n
  rw [h,stateAt,p,sub_zero] at k
  rw [dist_comm,dist_eq_norm,← norm_mul,sub_eq_zero.mp k.symm,norm_mul,norm_sub_rev z c]

public lemma gain_ne (p : ∀ i < n, s i ≠ 0) : gain s n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    exact mul_ne_zero (p _ (Nat.lt_succ_self _)) (ih fun i l ↦ p _ (l.trans (Nat.lt_succ_self _)))

public lemma nonvanishing (h : critical n a = 0) (p : ∀ i < n, critical i a ≠ 0) :
    force (multiplierAt a a) n ≠ 0 := by
  rw [force_critical]
  exact right_ne_zero_of_mul (centerDerivative_ne h p)

public lemma gain_center (a : ℂ) (n : ℕ) :
    ‖centerDerivative a n‖ =
    2*‖gain (multiplierAt a a) n‖ * ‖force (multiplierAt a a) n‖ := by
  rw [gain_dyn,force_critical,centerDerivative,norm_mul,norm_mul,
    show ‖(2:ℂ)‖ = 2 by simp]

end
end MandelbrotArea.Rigidity
