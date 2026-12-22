module

public import MandelbrotArea.SurgeryResponseQuartic
public import MandelbrotArea.PerturbMotion
public import MandelbrotArea.PerturbIdentify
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Ray.Misc.Complex

/-!
# The motion on the full attracting locus from its multiplier labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AtlasMotion
open Real (circleAverage)
open Perturbation Hybrid
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
/-- The parameter motion on the union of attracting components.
Extend by the identity elsewhere. No regularity outside is assumed. -/
@[expose] public def move (A : Atlas T) (e c : ℂ) : ℂ :=
  if h : c ∈ range (fun i ↦ A.loc i 0) then A.loc (Classical.choose h) e else c

public lemma move_loc (A : Atlas T) (e : ℂ) (i : Atlas.Label) :
    move A e (A.loc i 0) = A.loc i e := by
  have h : A.loc i 0 ∈ range (fun j ↦ A.loc j 0) := ⟨i,rfl⟩
  have v : Classical.choose h = i := A.separate (by simp : ‖(0:ℂ)‖ < 1) (Classical.choose_spec h)
  rw [move,dite_eq_left h,v]

public lemma start (A : Atlas T) : move A 0 = id := by
  ext z
  unfold move
  split
  next h => exact Classical.choose_spec h
  rfl

public lemma label_of (A : Atlas T) (v : c ∈ attracting) :
    ∃ i, A.loc i 0 = c := by rwa [← A.starts] at v

public lemma injective (A : Atlas T) (h : ‖e‖ < 1) : InjOn (move A e) attracting := by
  intro x m y p b
  obtain ⟨u,rfl⟩ := label_of A m
  obtain ⟨v,rfl⟩ := label_of A p
  rw [move_loc,move_loc] at b
  rw [A.separate h b]

public lemma size (A : Atlas T) (h : ‖e‖ < 1) (v : c ∈ attracting) :
    ‖move A e c‖ ≤ 4 := by
  obtain ⟨u,rfl⟩ := label_of A v
  rw [move_loc]
  exact A.loc_size _ h

public lemma on_component (A : Atlas T) (e : ℂ) (p : c ∈ U.val) :
    move A e c = (A.label U).g e (Hybrid.coord U c) := by
  obtain ⟨v,w⟩ := coord_mem p
  let i : Atlas.Label := (U,⟨Hybrid.coord U c,v⟩)
  have q : A.loc i 0 = c := by
    change (A.label U).g 0 (Hybrid.coord U c) = c
    exact (A.start U (mem_ball_zero_iff.mp v)).trans w
  exact (congrArg (move A e) q.symm).trans (move_loc A e i)
end AtlasMotion

end
end MandelbrotArea.Periods.Surgery
