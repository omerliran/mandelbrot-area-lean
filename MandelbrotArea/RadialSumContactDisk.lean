module

public import MandelbrotArea.RadialSumContactEndpoint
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

import Mathlib.Analysis.Complex.Poisson
/-!
# The continued multiplier logarithm in the packing disk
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

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Prefix
variable {u : ℝ}

/-- The logarithm already used to define height satisfies the packing
bound. The choice of the logarithm is fixed through the contact. -/
public lemma log_disk (e : Edge) (m : z ∈ ball (0:ℂ) 1) :
    (orderOf e.2.val:ℝ)*‖height e z‖^2 ≤
      Renorm.Packing.constant*period e.1*(height e z).re := by
  have t : Contact e.1 (target e) e.2.val (orderOf e.2.val) (raw e) :=
    branch_contact e.1 e.2
  have b : ‖raw e 1‖ = 1 := by rw [t.attachment,t.unit]
  obtain ⟨g,h,W,A,u⟩ := Renorm.Access.satellite_rays (High.child e.1 e.2) t
  have j := Renorm.Packing.rotation A u t.regular.continuousAt b
  rw [t.attachment] at j
  have v : orderOf e.2.val ≤ h := Nat.le_of_dvd u.pos (t.primitive.dvd_of_pow_eq_one h j)
  have l := Classical.choose_spec (log_exists e)
  have p := Renorm.Packing.edge (G:=branchLog e) A u t.regular.continuousAt b
    l.1.continuousOn l.2.1.continuousAt (fun _ v ↦ (height_eq e v).symm) m
  rw [real_height e m]
  apply le_trans (mul_le_mul_of_nonneg_right (show (orderOf e.2.val:ℝ) ≤ h by
    exact_mod_cast v) (sq_nonneg _))
  apply p.trans
  unfold Renorm.Packing.constant Renorm.Packing.width
  push_cast
  exact le_of_eq (by ring)

public lemma log_total (e : Edge) (a : AnalyticOnNhd ℂ g (ball 0 1))
    (u : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖^2 ≤ M*(height e z).re) :
    Summable (fun j ↦ ‖cumulative g j‖^2) ∧
    (∑' j, ‖cumulative g j‖^2) ≤ M*ratio e.2/2 := by
  have r := height_root e
  have b := total (f:=fun z ↦ (M:ℂ)*height e z)
    (fun _ h ↦ analyticAt_const.mul (height_analytic e _ h)) a
    (fun z h ↦ by rw [Complex.re_ofReal_mul]; exact u z h)
    (analyticAt_const.mul r.2.1) (by rw [r.1,mul_zero])
  rw [deriv_const_mul_field,r.2.2,Complex.re_ofReal_mul,Complex.neg_re,Complex.ofReal_re,
    mul_neg,neg_neg] at b
  exact b

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
