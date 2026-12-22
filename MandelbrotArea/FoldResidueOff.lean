module

public import MandelbrotArea.OrbitFoldClosed
public import MandelbrotArea.SurgeryRootFloorUniqueTail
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
# Quantitative exclusion of opposite pairs away from the central residue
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

public lemma off (s : InfiniteReturns c) (h : Level c q U V₀)
    (p : 0 < i) (l : i < q) (X : x ∈ orbitSet c ∩ tile c q U i)
    (Y : y ∈ orbitSet c) : 0 < ‖x+y‖ := by
  rw [norm_pos_iff]
  intro E
  have d : x = y := by
    apply unique_tail (j:=1) s h p l X Y l
    change x^2+c=y^2+c
    rw [eq_neg_of_add_eq_zero_left E,neg_sq]
  have e : x = 0 := by rw [← d] at E; exact (add_self_eq_zero.mp E)
  have Z : x ∈ tile c q U 0 := ⟨0,h.critical,e.symm⟩
  exact p.ne' ((label s h X.1).unique ⟨l,X.2⟩ ⟨h.pos,Z⟩)

/-- No opposite pair in the orbit closure can involve any given
noncentral residue. Compactness gives a quantitative version. -/
public lemma tile_gap (s : InfiniteReturns c) (h : Level c q U V₀)
    (p : 0 < i) (l : i < q) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ orbitSet c ∩ tile c q U i, ∀ y ∈ orbitSet c,
      r ≤ ‖x+y‖ := by
  obtain ⟨F,B⟩ := (partition s h).1 i l
  have C := F.prod (orbitSet_compact s)
  obtain ⟨⟨x,y⟩,⟨X,Y⟩,D⟩ := C.exists_isMinOn (B.prod ⟨_,start_mem c 0⟩)
    (continuous_fst.add continuous_snd).norm.continuousOn
  exact ⟨_,off s h p l X Y,fun x X y Y ↦ D (show (x,y) ∈ _ from ⟨X,Y⟩)⟩
end FoldResidue
end
end MandelbrotArea.Periods
