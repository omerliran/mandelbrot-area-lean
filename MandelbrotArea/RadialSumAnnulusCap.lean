module

public import MandelbrotArea.RadialSumAnnulusJoint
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

/-!
# A common annulus for all branches of one parent period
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

public theorem multiplier_cap (m : c ∈ MandelbrotArea.M) (l : 0 < p)
    (h : (orbit c z p).1 = z) : ‖(orbit c z p).2‖ ≤ (4:ℝ)^p := by
  have a : IsPeriodicPt (quad c) p z := (state _ _ _).1.symm.trans h
  have b (i : ℕ) : ‖point c z i‖ ≤ 2 :=
    periodic_bound m l ((state _ _ _).1.trans (a.apply_iterate i).eq)
  suffices ∀ i, ‖mulAt c z i‖ ≤ (4:ℝ)^i from this p
  intro i
  induction i with
  | zero => simp [mulAt,orbit]
  | succ i ih =>
    rw [mulAt_step,norm_mul,norm_mul,Complex.norm_two,pow_succ']
    exact mul_le_mul (by linarith only [b i]) ih (norm_nonneg _) (by norm_num)

@[expose] public def raw (e : Edge) := parentBranch e.1 e.2

public theorem raw_range (e : Edge) (h : z ∈ ball (0:ℂ) 1) :
    ‖raw e z‖ ∈ Ioc (1:ℝ) (4^(period e.1)) := by
  have l := branch_contact e.1 e.2
  obtain ⟨y,u,b⟩ := periodic l h
  refine ⟨l.outside z h,?_⟩
  rw [raw,← b]
  exact multiplier_cap (component_sub (target e) (inside _ h)) (period_pos _) u

public theorem raw_valence {J : Finset Edge} (h : ∀ e ∈ J, period e.1 = p) :
    Valence J raw (Arithmetic.count p) := by
  intro w F k
  apply valence h w⁻¹ F
  intro e a
  obtain ⟨r,b,m⟩ := k e a
  exact ⟨r,b,congrArg Inv.inv m⟩

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
