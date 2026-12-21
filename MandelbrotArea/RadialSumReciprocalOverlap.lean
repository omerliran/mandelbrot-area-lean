module

public import MandelbrotArea.RadialSumReciprocalMass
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
# Controlling the overlap of all regular sheets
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

/-- Distinct sheets through a value give distinct preimages, counting
the map label. -/
public theorem Valence.overlap (v : Valence I Y d) (u : ∀ i, Sheets (Y i) (W i))
    {F : Finset (ι × ℕ)} (h : ∀ e ∈ F, e.1 ∈ I ∧ w ∈ Y e.1 '' W e.1 e.2) :
    F.card ≤ d := by
  choose! z a b using fun e he ↦ (h e he).2
  let g := fun e : ι × ℕ ↦ (e.1,z e)
  have r : InjOn g F := by
    rintro ⟨i,n⟩ p ⟨j,m⟩ q k
    obtain ⟨rfl,y⟩ := Prod.mk.inj k
    congr 1
    by_contra e
    exact disjoint_left.mp ((u i).apart e) (a _ p) (y.symm ▸ a _ q)
  rw [← Finset.card_image_of_injOn r]
  apply v w
  intro e m
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp m
  exact ⟨(h _ l).1,(u _).sub _ (a _ l),b _ l⟩

public lemma Valence.pointwise (v : Valence I Y d) (u : ∀ i, Sheets (Y i) (W i))
    (b : ∀ i, MapsTo (Y i) (ball 0 1) (ball 0 1)) (n : ℕ) (w : ℂ) :
    (∑ e ∈ I ×ˢ Finset.range n, (Y e.1 '' W e.1 e.2).indicator (1:ℂ → ℝ≥0∞) w) ≤
      (ball (0:ℂ) 1).indicator (fun _ ↦ (d:ℝ≥0∞)) w := by
  by_cases l : w ∈ ball (0:ℂ) 1
  · rw [indicator_of_mem l]
    simp only [Set.indicator,Pi.one_apply,Finset.sum_boole]
    apply Nat.cast_le.mpr
    apply v.overlap u (w:=w)
    intro e h
    obtain ⟨x,y⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp x).1,y⟩
  rw [Finset.sum_eq_zero]
  · exact bot_le
  intro e _
  apply indicator_of_notMem
  rintro ⟨z,h,rfl⟩
  exact l (b _ ((u _).sub _ h))

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
