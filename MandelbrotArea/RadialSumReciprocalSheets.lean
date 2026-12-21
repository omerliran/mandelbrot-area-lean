module

public import MandelbrotArea.RadialSumReciprocalValence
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
# Measurable sheets for analytic maps of a disk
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

/-- A disjoint cover of the regular points sufficient for computing
the Jacobian integral. Critical points have zero integrand. -/
public structure Sheets (f : ℂ → ℂ) (P : ℕ → Set ℂ) : Prop where
  measurable : ∀ i, MeasurableSet (P i)
  sub : ∀ i, P i ⊆ ball 0 1
  inj : ∀ i, InjOn f (P i)
  apart : Pairwise (fun i j ↦ Disjoint (P i) (P j))
  cover : ∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0 → z ∈ ⋃ i, P i

public lemma sheets (a : AnalyticOnNhd ℂ f (ball 0 1)) : ∃ P, Sheets f P := by
  let S := {z : ℂ | z ∈ ball (0:ℂ) 1 ∧ deriv f z ≠ 0}
  have local_inj (x : ℂ) : ∃ U : Set ℂ, IsOpen U ∧ U ⊆ ball 0 1 ∧ InjOn f U ∧
      (x ∈ S → x ∈ U) := by
    by_cases h : x ∈ S
    · obtain ⟨r,p,F⟩ := Metric.mem_nhds_iff.mp ((a x h.1).hasStrictDerivAt.eventually_left_inverse h.2)
      refine ⟨ball x r ∩ ball 0 1,isOpen_ball.inter isOpen_ball,inter_subset_right,?_,
        fun _ ↦ ⟨mem_ball_self p,h.1⟩⟩
      intro z u w v e
      exact (F u.1).symm.trans ((congrArg _ e).trans (F v.1))
    exact ⟨∅,isOpen_empty,empty_subset _,injOn_empty _,fun d ↦ (h d).elim⟩
  choose U u v i w using local_inj
  obtain ⟨T,_,c,h⟩ := TopologicalSpace.countable_cover_nhdsWithin (s:=S) (f:=U)
    (fun x e ↦ mem_nhdsWithin_of_mem_nhds ((u x).mem_nhds (w x e)))
  obtain ⟨g,H⟩ := (c.insert 0).exists_eq_range (insert_nonempty _ _)
  let V := fun n ↦ U (g n)
  refine ⟨disjointed V,MeasurableSet.disjointed (fun n ↦ (u (g n)).measurableSet),
    fun n ↦ (disjointed_subset V n).trans (v _),
    fun n ↦ (i _).mono (disjointed_subset V n),disjoint_disjointed V,?_⟩
  intro z m e
  rw [iUnion_disjointed]
  obtain ⟨x,y,l⟩ := mem_iUnion₂.mp (h ⟨m,e⟩)
  obtain ⟨n,rfl⟩ := (show x ∈ range g by rw [← H]; exact mem_insert_of_mem _ y)
  exact mem_iUnion.mpr ⟨n,l⟩

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
