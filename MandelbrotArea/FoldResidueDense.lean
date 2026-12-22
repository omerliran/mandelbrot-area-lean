module

public import MandelbrotArea.FoldResiduePower
public import MandelbrotArea.UniformReturn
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Every tail of the critical orbit is dense in its closure
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

public lemma dense_tail (s : InfiniteReturns c) (N : ℕ) :
    orbitSet c ⊆ closure ((fun i ↦ critical i c) '' Set.Ici N) := by
  let T := (fun i ↦ critical i c) '' Set.Ici N
  have z : (0:ℂ) ∈ closure T := by
    rw [Metric.mem_closure_iff]
    intro ε b
    obtain ⟨_,_,h⟩ := Renorm.Contraction.Carve.uniform_return
    obtain ⟨i,f,v,_⟩ := frequently_atTop.mp (h c s ε b) N
    exact ⟨_,⟨i,f,rfl⟩,by rwa [dist_zero_left]⟩
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨m,rfl⟩
  suffices MapsTo (fun x ↦ point c x m) T T from this.closure (cont_point c m) z
  rintro _ ⟨i,u,rfl⟩
  exact ⟨i+m,Nat.le_trans u (Nat.le_add_right _ _),(OrbitFold.shift c i m).symm⟩

public lemma all_lags (s : InfiniteReturns c) (h : Tail c k δ) (b : 0 < l) (X : x ∈ orbitSet c) :
    δ*‖x‖^k ≤ ‖x+point c x l‖ := by
  obtain ⟨N,G⟩ := eventually_atTop.1 (h l b)
  have C : IsClosed {z : ℂ | δ*‖z‖^k ≤ ‖z+point c z l‖} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow k))
      (continuous_id.add (cont_point c l)).norm
  refine closure_minimal ?_ C (dense_tail s N X)
  rintro _ ⟨i,u,rfl⟩
  simp only [Set.mem_ofPred,OrbitFold.shift]
  exact G i u
end FoldResidue
end
end MandelbrotArea.Periods
