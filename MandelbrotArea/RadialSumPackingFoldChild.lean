module

public import MandelbrotArea.RadialSumPackingFoldInsert
public import MandelbrotArea.RadialSumAnnulusMoments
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
# A child map with the actual first jet at attachment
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


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

/-- An inward model matching both the value and first derivative of
a child chart at its point of attachment. -/
@[expose] public def child (s : ℝ) (v : Turn) (f : ℂ → ℂ) (z : ℂ) :=
  f v.val + (f v.val - f (insert s v z))/(s:ℂ)

public lemma contact_value (s : ℝ) (v : Turn) (f : ℂ → ℂ) :
    child s v f 1 = f v.val := by
  simp [child,at_one]

public lemma child_deriv (a : Scale s) (v : Turn)
    (h : DifferentiableAt ℂ f (insert s v z)) :
    HasDerivAt (child s v f) (deriv f (insert s v z) * (-(ratio v:ℂ)*v.val)) z := by
  have H := ((((h.hasDerivAt.comp z (insertion s v z)).const_sub (f v.val)).div_const
    (s:ℂ)).const_add (f v.val))
  have N := Complex.ofReal_ne_zero.mpr a.pos.ne'
  refine H.congr_deriv ?_
  rw [radius,Complex.ofReal_mul,ratio]
  field_simp

public lemma child_analytic (a : Scale s) (v : Turn)
    (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (child s v f) (ball 0 1) := by
  intro z m
  exact analyticAt_const.add ((analyticAt_const.sub
    ((h _ (maps a v m)).comp (entire s v z))).div_const)

public theorem contact_jet (a : Scale s) (U : ↑components) (v : Turn) :
    child s v (extended U) 1 = extended (target (U,v)) 1 ∧
    deriv (child s v (extended U)) 1 = deriv (extended (target (U,v))) 1 := by
  obtain ⟨R,h⟩ := Affine.contact U v
  have g := h.near.eq_of_nhds
  rw [comp_apply,h.attachment] at g
  have b : DifferentiableAt ℂ (extended U) (insert s v 1) := by
    rw [at_one]
    exact (at_circle U (unit_norm v).le).differentiableAt
  rw [contact_value,(child_deriv a v b).deriv,at_one,first_contact h]
  exact ⟨g,rfl⟩

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
