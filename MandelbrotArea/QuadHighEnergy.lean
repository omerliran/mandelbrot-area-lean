module

public import MandelbrotArea.QuadTaylorExclude
public import MandelbrotArea.QuadMomentSubpower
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

/-!
# Inverse derivative sums at arbitrary nonnegative integer orders
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
@[expose] public def atom (c : ℂ) (n i d : ℕ) :=
  (‖critical n c‖/‖critical i c‖)^d/‖dyn c (i+1)‖

@[expose] public def energy (c : ℂ) (n d : ℕ) :=
  ∑ i ∈ Finset.range n, atom c n i d

public lemma old (c : ℂ) (n : ℕ) : energy c n 2 = Weight.energy c n := rfl

public lemma positive (c : ℂ) (n m : ℕ) : 0 ≤ energy c n m := by
  unfold energy atom
  positivity

public lemma part (c : ℂ) (l : i ≤ n) (m : ℕ) :
    (∑ j ∈ Finset.range i, atom c n j m) ≤ energy c n m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun _ _ _ ↦ by unfold atom; positivity)

public lemma single (l : i < n) (c : ℂ) (m : ℕ) :
    atom c n i m ≤ energy c n m :=
  Finset.single_le_sum (f:=fun i ↦ atom c n i m)
    (fun _ _ ↦ by unfold atom; positivity) (Finset.mem_range.mpr l)

@[expose] public def cost (K : ℝ) (N : ℕ) := 128*K*4^(N+1)

public lemma pack {P : ℕ → ℂ → ℂ} (k : 1 ≤ K) (l : i ≤ n)
    (h : ∀ j < i, Fits (P j) N R (cost K N*atom c n j (N+1))) :
    Fits (fun z ↦ ∑ j ∈ Finset.range i, P j z) N R (cost K N*energy c n (N+1)) := by
  have t := one_pos.trans_le k
  have a := Fits.add (I:=Finset.range i) (D:=fun j ↦ cost K N*atom c n j (N+1))
    (H:=P) (fun j m ↦ h j (Finset.mem_range.mp m))
  rw [← Finset.mul_sum] at a
  exact a.mono le_rfl (mul_le_mul_of_nonneg_left (part c l _) (by unfold cost; positivity))

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
