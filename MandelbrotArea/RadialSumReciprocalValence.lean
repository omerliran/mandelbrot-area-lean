module

public import MandelbrotArea.RadialSumReciprocalRoot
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

/-!
# A shared degree bound for every parent of a fixed period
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

/-- The bound counts distinct pairs of a label and a point, and holds
even when different labels have overlapping images. -/
@[expose] public def Valence (I : Finset ι) (Y : ι → ℂ → ℂ) (d : ℕ) : Prop :=
  ∀ w : ℂ, ∀ F : Finset (ι × ℂ),
    (∀ e ∈ F, e.1 ∈ I ∧ e.2 ∈ ball (0:ℂ) 1 ∧ Y e.1 e.2 = w) → F.card ≤ d

public lemma inside (U : ↑components) (h : z ∈ ball (0:ℂ) 1) :
    extended U z ∈ U.val := by
  rw [Arc.restrict U h,← Dirichlet.image U]
  exact mem_image_of_mem _ h

public lemma injective {e e' : Edge} (a : z ∈ ball (0:ℂ) 1) (b : w ∈ ball (0:ℂ) 1)
    (h : extended (target e) z = extended (target e') w) :
    e = e' ∧ z = w := by
  have u : e = e' := by
    apply Affine.distinct
    apply Subtype.ext
    by_contra q
    have D := components_disjoint (target e).property (target e').property q
    exact disjoint_left.mp D (inside _ a) (h.symm ▸ inside _ b)
  subst e'
  rw [Arc.restrict _ a,Arc.restrict _ b] at h
  exact ⟨rfl,(inverseBranch (central (target e))).injective a b h⟩

/-- All the children of all parents of the same period share a single
degree bound. Each preimage gives a different parameter. -/
public theorem valence {J : Finset Edge} (t : ∀ e ∈ J, period e.1 = p) :
    Valence J value (Arithmetic.count p) := by
  intro w F h
  let g (x : Edge × ℂ) := extended (target x.1) x.2
  have u : InjOn g F := by
    intro x a y b k
    exact Prod.ext (injective (h x a).2.1 (h y b).2.1 k).1
      (injective (h x a).2.1 (h y b).2.1 k).2
  rw [← Finset.card_image_of_injOn u]
  refine (Finset.card_le_card ?_).trans (fiber_card p w⁻¹)
  intro c v
  obtain ⟨x,a,rfl⟩ := Finset.mem_image.mp v
  exact parameter_mem (t _ (h x a).1) (h x a).2.1 (h x a).2.2

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
