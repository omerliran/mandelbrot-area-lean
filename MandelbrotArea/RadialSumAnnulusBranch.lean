module

public import MandelbrotArea.RadialSumAnnulusLift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# The logarithm measured from each attachment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}
variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}

public theorem raw_analytic (e : Edge) : AnalyticOnNhd ℂ (raw e) (ball 0 1) :=
  (branch_contact e.1 e.2).analytic

public theorem log_exists (e : Edge) :
    ∃ g, AnalyticOnNhd ℂ g (ball 0 1) ∧ AnalyticAt ℂ g 1 ∧
      g 1 = Complex.log (raw e 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, raw e z = Complex.exp (g z)) ∧
      raw e =ᶠ[𝓝 1] fun z ↦ Complex.exp (g z) := by
  have a := branch_contact e.1 e.2
  exact analytic_log a.analytic (fun _ m ↦ norm_pos_iff.mp (one_pos.trans (a.outside _ m)))
    a.regular (a.attachment.trans_ne (parent_nonzero a))

@[expose] public def branchLog (e : Edge) := Classical.choose (log_exists e)
@[expose] public def height (e : Edge) (z : ℂ) := branchLog e z - branchLog e 1

public theorem height_analytic (e : Edge) : AnalyticOnNhd ℂ (height e) (ball 0 1) :=
  fun z h ↦ ((Classical.choose_spec (log_exists e)).1 z h).sub analyticAt_const

public theorem height_eq (e : Edge) (m : z ∈ ball (0:ℂ) 1) :
    raw e z = Complex.exp (branchLog e z) :=
  (Classical.choose_spec (log_exists e)).2.2.2.1 z m

public theorem height_root (e : Edge) :
    height e 1 = 0 ∧ AnalyticAt ℂ (height e) 1 ∧ deriv (height e) 1 = -(ratio e.2:ℂ) := by
  obtain ⟨_,a,_,_,y⟩ := Classical.choose_spec (log_exists e)
  have h : Contact e.1 (target e) e.2.val (orderOf e.2.val) (raw e) := branch_contact e.1 e.2
  refine ⟨sub_self _,a.sub analyticAt_const,(a.differentiableAt.hasDerivAt.sub_const _).deriv.trans ?_⟩
  have t := y.deriv_eq
  rw [a.differentiableAt.hasDerivAt.cexp.deriv,← y.eq_of_nhds,
    tangent_deriv h] at t
  change _ = raw e 1 * deriv (branchLog e) 1 at t
  rw [h.attachment] at t
  exact mul_left_cancel₀ (parent_nonzero h) (t.symm.trans (mul_comm _ _))

public lemma height_deriv (e : Edge) (m : z ∈ ball (0:ℂ) 1) :
    deriv (height e) z = deriv (branchLog e) z :=
  (((Classical.choose_spec (log_exists e)).1 z m).differentiableAt.hasDerivAt.sub_const _).deriv

public theorem height_density (e : Edge) (l : period e.1 = p)
    (m : z ∈ ball (0:ℂ) 1) :
    ENNReal.ofReal (‖deriv (height e) z‖^2) =
      ENNReal.ofReal (‖deriv (raw e) z‖^2)*density (4^p) (raw e z) := by
  rw [height_deriv e m,← l]
  exact log_jacobian ((Classical.choose_spec (log_exists e)).1 z m)
    ((isOpen_ball.eventually_mem m).mono fun _ a ↦ height_eq e a) (raw_range e m)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
