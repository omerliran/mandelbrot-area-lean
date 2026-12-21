module

public import MandelbrotArea.SurgeryCauchyPolar
public import MandelbrotArea.SurgeryCauchySeparation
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

/-!
# Summing over all depths of one tree
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- The depth is retained in the index, so each derivative uses its own iterate. -/
@[expose] public def forest (c w : ℂ) (J : Finset ℕ) : Finset (Σ _ : ℕ, ℂ) :=
  J.sigma (nodes c w)

public lemma disjoint (s : c ∈ M) (a : 5 ≤ ‖w‖) (J : Finset ℕ) :
    (forest c w J : Set (Σ _ : ℕ, ℂ)).PairwiseDisjoint
      (fun i ↦ ball i.2 (room c i.1 i.2)) := by
  rintro ⟨n,x⟩ u ⟨m,y⟩ v t
  have e : x ∈ nodes c w n := (Finset.mem_sigma.mp u).2
  have f : y ∈ nodes c w m := (Finset.mem_sigma.mp v).2
  refine Set.disjoint_left.mpr fun z i j ↦ ?_
  have b : dist z x < room c n x := mem_ball.mp i
  have d : dist z y < room c m y := mem_ball.mp j
  rcases le_total (room c m y) (room c n x) with r|r
  · obtain ⟨rfl,rfl⟩ := apart s a e f (mem_ball.mpr (by
      linarith only [b,d,r,dist_triangle_left y x z]))
    exact t rfl
  · obtain ⟨rfl,rfl⟩ := apart s a f e (mem_ball.mpr (by
      linarith only [b,d,r,dist_triangle_left x y z]))
    exact t rfl

public lemma budget (s : c ∈ M) (a : 5 ≤ ‖w‖) (J : Finset ℕ) (j : ℕ) :
    (∑ n ∈ J, ∑ x ∈ nodes c w n, (room c n x)^2 / dist (critical j c) x) ≤
      16 * (2+‖w‖) := by
  rw [Finset.sum_sigma']
  refine polar (by positivity) ?_ ?_ ?_ (disjoint s a J)
  · exact fun i m ↦ (node_disk s a (Finset.mem_sigma.mp m).2).1
  · intro i m
    have e := (Finset.mem_sigma.mp m).2
    linarith only [(node_disk s a e).1,away s a e j]
  · intro i m
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (critical_bound s j)
      (inside (member_bound s) a (Finset.mem_sigma.mp m).2))
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
