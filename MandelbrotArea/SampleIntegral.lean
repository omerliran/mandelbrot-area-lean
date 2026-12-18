module

public import MandelbrotArea.PolynomialSamples
public import MandelbrotArea.ElementaryIntegral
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Unit-interval quadrature for a lattice series
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
open PolynomialGrid (evalZ)


@[expose] public def quadrature (p : 0 < D) (P : MvPolynomial (Fin D) ℤ) :=
  (formula (Code.ofPos p) P).integrand

public structure IntegralValue (φ : ℝ → ℝ) (a : ℝ) : Prop where
  elementary : Elementary φ
  regular : AnalyticOnNhd ℝ φ (Ico 0 1)
  finite : IntegrableOn φ (Ioo 0 1)
  value : (∫ t in Ioo (0:ℝ) 1, φ t) = a

public theorem lattice (p : 0 < D) (P : MvPolynomial (Fin D) ℤ) (q : ∀ x, 0 < evalZ P x)
    (s : HasSum (LatticeTheta.term P (1/4)) (a:ℂ)) : IntegralValue (quadrature p P) a := by
  let c := Code.ofPos p
  obtain ⟨l,m,n⟩ := (formula c P).quadrature (samples c P q s)
  exact ⟨(formula c P).elementary,l,m,n⟩

end
end MandelbrotArea.AnalyticSum
