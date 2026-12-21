module

public import MandelbrotArea.RadialSumWindowNorm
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
# Project the actual and inherited matrices on the same finite set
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

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

namespace Windows
variable {F G : Finset ℕ} {u v₀ : ℕ → ℂ} {D₀ : Finset (ℕ × ℕ)}

@[expose] public def actualPart (s : ℝ) (F : Finset ℕ) (U : ↑components) :=
  potential s (cut F U)

@[expose] public def inheritedPart (s : ℝ) (F : Finset ℕ) (e : Edge) :=
  potential s (child s e.2 (cut F e.1))

@[expose] public def assigned (s : ℝ) (F : Finset ℕ) : ↑components → ℝ :=
  Function.extend target (inheritedPart s F) (fun _ ↦ 0)

public lemma actual_eq (a : Scale s) (F : Finset ℕ) (U : ↑components) :
    ∑ x ∈ F ×ˢ F, term s U x = (actualPart s F U:ℂ) := packed a F (modes U)

public lemma inherited_eq (a : Scale s) (F : Finset ℕ) (e : Edge) :
    ∑ x ∈ F ×ˢ F, incoming s e x = (inheritedPart s F e:ℂ) := by
  have h := (admissible F (modes e.1)).analytic
  rw [inheritedPart,cut,← recover a (child_analytic a _ h),
    eq_on a (density_eq a e.2 h),mul]
  simp only [incoming,← Finset.mul_sum]
  apply congrArg
  let Y := fun x : ℕ × ℕ ↦ fun z : ℂ ↦
    (modes e.1 x.1 * conj (modes e.1 x.2)) * (basis x.1 x.2 ∘ insert s e.2) z
  have E : density (primitive F (modes e.1)) ∘ insert s e.2 =
      fun z ↦ ∑ x ∈ F ×ˢ F, Y x z := by
    funext z
    exact squared F (modes e.1) _
  have C (x : ℕ × ℕ) (_ : x ∈ F ×ˢ F) : ContinuousOn (Y x) (closedBall 0 1) :=
    (continuous_const.mul ((continuous_basis _ _).comp (continuous_insert _ _))).continuousOn
  rw [E,sum a _ Y C]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul _ _ _).symm

public lemma assigned_eq (a : Scale s) (F : Finset ℕ) (U : ↑components) :
    ∑ x ∈ F ×ˢ F, before s U x = (assigned s F U:ℂ) := by
  unfold before assigned
  by_cases m : U ∈ range target
  · obtain ⟨e,rfl⟩ := m
    simp only [Affine.distinct.extend_apply]
    exact inherited_eq a F e
  simp [Function.extend_apply' _ _ _ m]

public lemma delta_eq (a : Scale s) (F : Finset ℕ) (U : ↑components) :
    ∑ x ∈ F ×ˢ F, delta s U x = ((actualPart s F U-assigned s F U:ℝ):ℂ) := by
  simp only [delta,Finset.sum_sub_distrib,actual_eq a,assigned_eq a,Complex.ofReal_sub]
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
