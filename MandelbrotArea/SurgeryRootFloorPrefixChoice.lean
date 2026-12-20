module

public import MandelbrotArea.SurgeryRootFloorPrefixRecord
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
# The score or inverse alternative from a count on the initial block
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

/-- Only the tested prefix contributes to the count. No positional
or derivative conditions are imposed between that prefix and n. -/
public theorem prefix_choice (a₀ : 1 ≤ C) (w₀ : ∀ m, Retreat C m)
    (b k : ℕ) (K : ℝ) (p : 0 < η) :
    ∃ γ D : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ},
      c ∉ attracting → n+1 ≤ b*t →
      (∀ i < t, (1-γ)*‖critical n c‖ ≤ ‖critical i c‖) →
      ‖dyn c (n+1)‖ ≤ K →
      (slowFailures c n t η (C^(k+1)*516^b)).card ≤ k →
      (∃ U : ↑components, t < period U ∧ period U ≤ n+1 ∧ score c U ≤ D) ∨
      (Backward.Inverse c (critical n c) c n (γ*‖critical n c‖) ∧
        γ ≤ 2*scaleCost*‖dyn c (n+1)‖ ∧
        ∀ i ≤ n, ∀ x, (quad c)^[i] x = 0 →
          γ*‖critical n c‖^2 ≤ 2*‖dyn c (n+1)‖*dist x c) := by
  obtain ⟨γ,D,u,v,d,H⟩ := prefix_record a₀ w₀ b (k+1) K p
  refine ⟨γ,D,u,v,d,?_⟩
  intro c n t s I h a F
  by_cases M : MissesScore c t n D
  · have A : Backward.Inverse c (critical n c) c n (γ*‖critical n c‖) :=
      Classical.byContradiction fun f ↦ (Nat.not_succ_le_self k) ((H s I h a M f).trans F)
    exact Or.inr ⟨A,disk_protection s (by linarith only [v]) A⟩
  left
  unfold MissesScore at M
  push Not at M
  exact M

public theorem prefix_eventual (a₀ : 1 ≤ C) (w₀ : ∀ m, Retreat C m)
    (b k : ℕ) (K : ℝ) (p : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ∀ t : ℕ, n+1 ≤ b*t →
      (∀ i < t, (1-γ)*‖critical n c‖ ≤ ‖critical i c‖) →
      (slowFailures c n t η (C^(k+1)*516^b)).card ≤ k →
      Backward.Inverse c (critical n c) c n (γ*‖critical n c‖) := by
  obtain ⟨γ,D,u,v,d,H⟩ := prefix_choice a₀ w₀ b k K p
  refine ⟨γ,u,v,?_⟩
  intro c s f
  by_contra bad
  apply f
  apply VariableDisk.repeated d
  rw [frequently_atTop]
  intro N
  obtain ⟨n,q,z⟩ := ((not_eventually.mp bad).and_eventually (eventually_ge_atTop (b*N))).exists
  push Not at q
  obtain ⟨a,t,I,h,F,B⟩ := q
  obtain ⟨U,L,_,Z⟩ := (H s I h a F).resolve_right (fun g ↦ B g.1)
  have M : N < t := lt_of_not_ge fun l ↦
    (show b*N < b*t by omega).not_ge (Nat.mul_le_mul_left _ l)
  exact ⟨period U-1,by omega,U,by omega,Z⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
