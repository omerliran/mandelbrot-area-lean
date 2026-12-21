module

public import MandelbrotArea.TraceTubeTwo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Borel sheets and a valence bound on arbitrary measurable sets
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

public structure Sheets (f : ℂ → ℂ) (S : Set ℂ) (P : ℕ → Set ℂ) : Prop where
  measurable : ∀ i, MeasurableSet (P i)
  sub : ∀ i, P i ⊆ S
  inj : ∀ i, InjOn f (P i)
  apart : Pairwise (fun i j ↦ Disjoint (P i) (P j))
  cover : ∀ z ∈ S, deriv f z ≠ 0 → z ∈ ⋃ i, P i

/-- Countably many Borel sheets for an arbitrary measurable restriction. -/
public theorem sheets (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S) :
    ∃ P, Sheets f S P := by
  let D := {z : ℂ | deriv f z ≠ 0}
  have local_inj (x : ℂ) : ∃ U : Set ℂ, IsOpen U ∧ InjOn f U ∧
      (x ∈ D → x ∈ U) := by
    by_cases h : x ∈ D
    · obtain ⟨r,p,F⟩ := Metric.mem_nhds_iff.mp
        ((a x).hasStrictDerivAt.eventually_left_inverse h)
      refine ⟨ball x r,isOpen_ball,?_,fun _ ↦ mem_ball_self p⟩
      intro z u w v e
      exact (F u).symm.trans ((congrArg _ e).trans (F v))
    exact ⟨∅,isOpen_empty,injOn_empty _,fun d ↦ (h d).elim⟩
  choose U u i w using local_inj
  obtain ⟨T,_,c,h⟩ := TopologicalSpace.countable_cover_nhdsWithin (s:=D) (f:=U)
    (fun x e ↦ mem_nhdsWithin_of_mem_nhds ((u x).mem_nhds (w x e)))
  obtain ⟨g,H⟩ := (c.insert 0).exists_eq_range (insert_nonempty _ _)
  let V := fun n ↦ U (g n) ∩ S
  refine ⟨disjointed V,MeasurableSet.disjointed (fun n ↦ ((u (g n)).measurableSet).inter b),
    fun n ↦ (disjointed_subset V n).trans inter_subset_right,
    fun n ↦ (i _).mono ((disjointed_subset V n).trans inter_subset_left),disjoint_disjointed V,?_⟩
  intro z m e
  rw [iUnion_disjointed]
  obtain ⟨x,y,l⟩ := mem_iUnion₂.mp (h e)
  obtain ⟨n,rfl⟩ := (show x ∈ range g by rw [← H]; exact mem_insert_of_mem _ y)
  exact mem_iUnion.mpr ⟨n,l,m⟩

@[expose] public def Valence (f : ℂ → ℂ) (S : Set ℂ) (n : ℕ) :=
  ∀ w : ℂ, ∀ I : Finset ℂ, (∀ z ∈ I, z ∈ S ∧ f z = w) → I.card ≤ n

public theorem overlap (v : Valence f S n) (u : Sheets f S P)
    {F : Finset ℕ} (h : ∀ i ∈ F, w ∈ f '' P i) :
    F.card ≤ n := by
  choose! z a b using h
  have r : InjOn z F := by
    intro i p j q k
    by_contra e
    exact disjoint_left.mp (u.apart e) (a _ p) (k.symm ▸ a _ q)
  rw [← Finset.card_image_of_injOn r]
  apply v w
  intro e m
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp m
  exact ⟨u.sub _ (a _ l),b _ l⟩
end Tube

end
end MandelbrotArea.Periods.Backward
