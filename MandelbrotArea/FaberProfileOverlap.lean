module

public import MandelbrotArea.FaberProfileBudget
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
/-!
# Every overlap in a growing square reads a different earlier coefficient
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

variable {K : ℕ} {ξ ζ : ℕ × ℕ} {U V : ℕ × ℕ → ℝ}

local notation "Past" => (Σ _a : ℕ × ℕ, ℕ)
@[expose] public def past (K : ℕ) : Finset Past :=
  (box K).sigma (fun x ↦ range x.1)

@[expose] public def source (n : ℕ) (x : Past) :=
  (x.2,(x.1.1-x.2)*shift n+x.1.2)

public lemma past_mem {x : Past} :
    x ∈ past K ↔ (x.1.1 < K ∧ x.1.2 < K) ∧ x.2 < x.1.1 := by
  simp only [past,Finset.mem_sigma,mem_box,Finset.mem_range]

public lemma far {x : Past} (h : x ∈ past K) :
    shift n ≤ (source n x).2 :=
  (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (past_mem.mp h).2)).trans (Nat.le_add_right ..)

public lemma separates (e : K ≤ shift n) :
    InjOn (source n) (past K) := by
  rintro ⟨⟨m,j⟩,i⟩ H ⟨⟨a,b⟩,c⟩ G y
  have w := past_mem.mp H
  have u := past_mem.mp G
  simp only [source,Prod.mk.injEq] at y
  obtain ⟨rfl,y⟩ := y
  have z : place n (m-i) j = place n (a-i) b := by
    rw [place,place,Nat.add_assoc,Nat.add_assoc,y]
  obtain ⟨d,rfl⟩ := place_inj (w.1.2.trans_le e) (u.1.2.trans_le e) z
  simp only at w u
  rw [show m=a by omega]

public lemma outside (e : K ≤ shift n) :
    Disjoint (box K) ((past K).image (source n)) := by
  rw [Finset.disjoint_left]
  rintro x h g
  obtain ⟨y,t,rfl⟩ := Finset.mem_image.mp g
  exact (mem_box.mp h).2.not_ge (e.trans (far t))
end Profile
end
end MandelbrotArea.Faber
