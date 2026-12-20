module

public import MandelbrotArea.SurgeryRootFloorRetreat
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
# Many separated failures with simultaneous time and slope bounds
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

/-- A chain with simultaneous derivative estimates. -/
public theorem retreat_chain (a : 1 ≤ C) (w : Retreat C m)
    (k : ℕ) (p : 0 < δ) (v : δ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → (∀ i < n, ‖y‖ ≤ ‖critical i c‖) →
      Unprotected c y (γ*‖y‖) n →
      ∃ F : ℕ → ℕ, F 0 = n ∧
        (∀ i ≤ k, Unprotected c y (δ*‖y‖) (F i) ∧
          timed c (F i) ≤ (C^m)^i * timed c n) ∧
        ∀ i < k, 2^m*F (i+1) ≤ F i ∧ timed c (F (i+1)) ≤ C^m*timed c (F i) := by
  induction k with
  | zero =>
    refine ⟨δ,p,le_rfl,?_⟩
    intro c y n _ _ _ f
    refine ⟨fun _ ↦ n,rfl,fun i l ↦ ?_,by simp⟩
    rw [show i = 0 by omega]
    exact ⟨f,by simp⟩
  | succ k ih =>
    obtain ⟨α,u,q,A⟩ := ih
    obtain ⟨β,b,o,B⟩ := w u (q.trans v)
    refine ⟨β,b,o.trans q,?_⟩
    intro c y n s r h f
    obtain ⟨j,l,g,Y⟩ := B s r h f
    have d : j ≤ n := (Nat.le_mul_of_pos_left j (by positivity : 0 < (2:ℕ)^m)).trans l
    obtain ⟨F,x,z,e⟩ := A s r (fun i y ↦ h i (y.trans_le d)) g
    let G : ℕ → ℕ := fun i ↦ Nat.casesOn i n F
    refine ⟨G,rfl,?_,?_⟩
    · rintro (_|i) I
      · exact ⟨f.mono (mul_le_mul_of_nonneg_right (o.trans q) r.le),by simp [G]⟩
      obtain ⟨y,Z⟩ := z i (Nat.le_of_succ_le_succ I)
      have P : 0 < C := zero_lt_one.trans_le a
      rw [pow_succ (C^m),mul_assoc]
      exact ⟨y,Z.trans (mul_le_mul_of_nonneg_left Y (by positivity))⟩
    rintro (_|i) I
    · simp only [G,x]
      exact ⟨l,Y⟩
    exact e i (Nat.lt_of_succ_lt_succ I)

end
end MandelbrotArea.Periods.Surgery.RootFloor
