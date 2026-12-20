module

public import MandelbrotArea.SurgeryRootFloorControlledHalf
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
# The same failure and slope bound at arbitrary time ratios
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

/-- A common constant for all time factors and all requested
relative disk radii. -/
@[expose] public def Retreat (C : ℝ) (m : ℕ) :=
  ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → (∀ i < n, ‖y‖ ≤ ‖critical i c‖) →
      Unprotected c y (γ*‖y‖) n →
      ∃ i : ℕ, 2^m*i ≤ n ∧ Unprotected c y (δ*‖y‖) i ∧
        timed c i ≤ C^m*timed c n

public theorem Retreat.iterate (w : Retreat C 1) (a : 1 ≤ C) : ∀ m, Retreat C m := by
  have H := @w
  unfold Retreat at H
  simp only [pow_one] at H
  intro m
  induction m with
  | zero =>
    intro δ p _
    refine ⟨δ,p,le_rfl,?_⟩
    intro c y n _ _ _ h
    exact ⟨n,by simp,h,by simp⟩
  | succ m ih =>
    intro δ p v
    obtain ⟨β,u,q,Y⟩ := ih p v
    obtain ⟨γ,l,g,F⟩ := H u (q.trans v)
    refine ⟨γ,l,g.trans q,?_⟩
    intro c y n s r h w
    obtain ⟨j,J,d,b⟩ := F s r h w
    obtain ⟨i,I,z,G⟩ := Y s r (fun k e ↦ h k (by omega)) d
    refine ⟨i,?_,z,?_⟩
    · rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 2 I).trans J
    have P : 0 < C := zero_lt_one.trans_le a
    rw [pow_succ,mul_assoc]
    exact G.trans (mul_le_mul_of_nonneg_left b (by positivity))

public theorem retreat_all : ∃ C : ℝ, 1 ≤ C ∧ ∀ m, Retreat C m := by
  obtain ⟨C,a,H⟩ := controlled_half
  refine ⟨C,a,Retreat.iterate ?_ a⟩
  intro δ u v
  simpa only [pow_one] using H u v

end
end MandelbrotArea.Periods.Surgery.RootFloor
