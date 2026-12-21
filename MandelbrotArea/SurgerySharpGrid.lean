module

public import MandelbrotArea.SurgerySlidingFlexible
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
# Partition all sliding windows by the residue of the right endpoint
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
namespace Sharp
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def cut (m i : ℕ) := (i+1-m,i+1)

@[expose] public def grid (m n j : ℕ) :=
  ((Finset.range (n+1)).filter fun i ↦ i%m=j).image (cut m)

public lemma separated (g : 0 < m) (n j : ℕ) : Separate (n+1) (grid m n j) := by
  constructor
  · intro l h
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp h
    have y := Finset.mem_range.mp (Finset.mem_filter.mp u).1
    simp only [cut]
    omega
  intro a u b v k
  obtain ⟨i,x,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨l,y,rfl⟩ := Finset.mem_image.mp v
  have h : i ≡ l [MOD m] :=
    (Finset.mem_filter.mp x).2.trans (Finset.mem_filter.mp y).2.symm
  have p : i ≠ l := fun w ↦ k (congrArg _ w)
  simp only [cut]
  rcases lt_or_gt_of_ne p with e|e
  · have := h.add_le_of_lt e
    omega
  have := h.symm.add_le_of_lt e
  omega

public theorem grid_sum (g : 0 < m) (n : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ j ∈ Finset.range m, ∑ l ∈ grid m n j, f l =
      ∑ i ∈ Finset.range (n+1), f (cut m i) := by
  refine Eq.trans ?_ (group (n:=n) g (fun i ↦ f (cut m i)))
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_image ?_
  intro i _ k _ h
  simpa only [cut,Nat.succ.injEq] using congrArg Prod.snd h
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
