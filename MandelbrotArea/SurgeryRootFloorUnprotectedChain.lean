module

public import MandelbrotArea.SurgeryRootFloorUnprotected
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
# Multiple time scales of failed branches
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


/-- Failure at a sufficiently small scale forces visits at each of
arbitrarily many widely separated times. Every one of them must
itself lack the prescribed branch, even if the derivative is large. -/
public theorem unprotected_chain (k m : ℕ) (p : 0 < δ) (v : δ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → (∀ i < n, ‖y‖ ≤ ‖critical i c‖) →
      Unprotected c y (γ*‖y‖) n →
      ∃ f : ℕ → ℕ, f 0 = n ∧ (∀ i ≤ k, Unprotected c y (δ*‖y‖) (f i)) ∧
        ∀ i < k, 2^m*f (i+1) ≤ f i := by
  induction k with
  | zero =>
    refine ⟨δ,p,le_rfl,?_⟩
    intro c y n _ _ _ h
    exact ⟨fun _ ↦ n,rfl,fun _ _ ↦ h,by simp⟩
  | succ k ih =>
    obtain ⟨α,u,q,A⟩ := ih
    obtain ⟨β,b,a,B⟩ := unprotected_earlier m u (q.trans v)
    refine ⟨β,b,a.trans q,?_⟩
    intro c y n s r h f
    obtain ⟨j,o,g⟩ := B s r h f
    have w : j ≤ n := (Nat.le_mul_of_pos_left j (by positivity : 0 < (2:ℕ)^m)).trans o
    obtain ⟨F,x,z,d⟩ := A s r (fun i e ↦ h i (e.trans_le w)) g
    let G : ℕ → ℕ := fun i ↦ Nat.casesOn i n F
    refine ⟨G,rfl,?_,?_⟩
    · rintro (_|i) l
      · exact f.mono (mul_le_mul_of_nonneg_right (a.trans q) r.le)
      exact z i (Nat.le_of_succ_le_succ l)
    rintro (_|i) l
    · change 2^m*F 0 ≤ n
      rwa [x]
    exact d i (Nat.lt_of_succ_lt_succ l)

end
end MandelbrotArea.Periods.Surgery.RootFloor
