module

public import MandelbrotArea.BackwardTest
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

/-!
Evaluate the precritical velocity by a signed tail of inverse
dynamical derivatives. The sum includes the term at the last
iterate, whereas the tail excludes its starting index.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}
variable {y b : ℝ}

@[expose] public def derivative (c z : ℂ) (i : ℕ) := gain (multiplierAt c z) i

@[expose] public def partialSum (c z : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), (derivative c z j)⁻¹

@[expose] public def rest (c z : ℂ) (n i : ℕ) :=
  partialSum c z n - partialSum c z i

@[expose] public def velocity (c z : ℂ) (n i : ℕ) :=
  -(derivative c z i * rest c z n i)

@[expose] public def theta (c z : ℂ) (n : ℕ) : ℝ :=
  ‖c-z‖ * ∑ i ∈ Finset.range n,
    ‖derivative c z i‖ / (4*‖stateAt c z i‖) *
      (1+3*‖rest c z n i / partialSum c z n‖)^2

public structure Lands (c z : ℂ) (n : ℕ) : Prop where
  end_x : (quad c)^[n] z = 0
  ne : ∀ i < n, stateAt c z i ≠ 0

public lemma at_zero (c z : ℂ) (n : ℕ) : 1 - velocity c z n 0 = partialSum c z n := by
  rw [velocity,show derivative c z 0 = 1 by rfl,rest,
    show partialSum c z 0 = 1 by simp [partialSum,derivative,gain]]
  ring

public lemma weight_eq (c z : ℂ) (i : ℕ) :
    weight (stateAt c z) i = ‖derivative c z i‖ := rfl

public lemma next (c z : ℂ) (i : ℕ) : derivative c z (i+1) =
    2*stateAt c z i*derivative c z i := by rw [derivative,gain]; rfl

public lemma rest_step (c z : ℂ) (n i : ℕ) :
    rest c z n i = rest c z n (i+1) + (derivative c z (i+1))⁻¹ := by
  unfold rest
  rw [show partialSum c z (i+1) = partialSum c z i + (derivative c z (i+1))⁻¹ from
    Finset.sum_range_succ _ _]
  ring

namespace Lands
variable (h : Lands c z n)
include h

public lemma nonzero (p : i ≤ n) : derivative c z i ≠ 0 :=
  gain_ne fun _ l ↦ mul_ne_zero two_ne_zero (h.ne _ (l.trans_le p))

public lemma jet (p : i < n) : velocity c z n (i+1) =
    2*stateAt c z i*velocity c z n i + 1 := by
  rw [velocity,velocity,rest_step c z n i,mul_neg,← mul_assoc,← next,mul_add,
    mul_inv_cancel₀ (h.nonzero p)]
  ring

public theorem linear : Linear c n (stateAt c z) (velocity c z n) := by
  refine ⟨fun i _ ↦ ?_,fun _ ↦ h.jet,h.end_x,by simp [velocity,rest],h.ne⟩
  rw [stateAt,iterate_succ_apply']; rfl

public theorem theta_eq :
    theta c z n = test c (stateAt c z) (velocity c z n) n := by
  rw [test,theta,at_zero,show stateAt c z 0 = z from rfl]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  have k := Finset.mem_range.mp hi
  have p := norm_pos_iff.mpr (h.nonzero k.le)
  rw [weight_step,weight_eq,velocity,norm_neg,norm_mul,norm_div]
  rw [show ‖derivative c z i‖ + 3*(‖derivative c z i‖ * ‖rest c z n i‖)/‖partialSum c z n‖ =
    ‖derivative c z i‖ * (1+3*(‖rest c z n i‖/‖partialSum c z n‖)) by ring,mul_pow]
  have u := norm_pos_iff.mpr (h.ne i k)
  field_simp
  norm_num

public theorem fit (d : c ≠ z) (u : partialSum c z n ≠ 0) (b : theta c z n < 1) :
    Fits c z n 3 := by
  exact h.linear.fit d (by rw [at_zero]; exact u) (h.theta_eq ▸ b)

end Lands

end Backward

end
end MandelbrotArea.Rigidity
