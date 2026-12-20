module

public import MandelbrotArea.SurgeryRootFloorStraightPassage
public import MandelbrotArea.SurgeryRootFloorPassageChoice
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
# Relative inverse disks at every late accessible visit under noncoverage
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

/-- At fixed relative radius both the passage width and the clearance
conditions are measured in units of the terminal modulus. -/
@[expose] public def Access (c : ℂ) (n t : ℕ) (ε : ℝ) :=
  Passage c (critical n c) t (ε*‖critical n c‖) (1/ε)

public theorem access_choice (b : ℕ) (a : 1 ≤ K) (p : 0 < ε) (v : ε ≤ 1) :
    ∃ δ D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < D ∧
      ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting → n+1 ≤ b*t →
      Access c n t ε → ‖dyn c (n+1)‖ ≤ K →
      (∃ U : ↑components, t < period U ∧ period U ≤ n+1 ∧ score c U ≤ D) ∨
      Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) := by
  obtain ⟨δ,D,u,w,l,H⟩ := passage_choice b (1/ε) a
  refine ⟨δ*ε,D,mul_pos u p,(mul_le_of_le_one_right u.le v).trans (by linarith only [w]),l,?_⟩
  intro c n t s I h k
  rw [mul_assoc δ]
  exact H s (mul_pos p (norm_pos_iff.mpr (LocalSize.no_zero s n))) I h k

public theorem access_eventual (b : ℕ) (a : 1 ≤ K) (x : 0 < ε) (y : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ∀ t : ℕ, n+1 ≤ b*t →
        Access c n t ε →
        Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) := by
  obtain ⟨δ,D,p,v,w,H⟩ := access_choice b a x y
  refine ⟨δ,p,v,?_⟩
  intro c s f
  by_contra bad
  apply f
  apply VariableDisk.repeated w
  rw [frequently_atTop]
  intro N
  obtain ⟨n,q,z⟩ := ((not_eventually.mp bad).and_eventually (eventually_ge_atTop (b*N))).exists
  push Not at q
  obtain ⟨k,t,I,h,B⟩ := q
  obtain ⟨U,L,_,Z⟩ := (H s I h k).resolve_right B
  have M : N < t := lt_of_not_ge fun l ↦
    (show b*N < b*t by omega).not_ge (Nat.mul_le_mul_left _ l)
  exact ⟨period U-1,by omega,U,by omega,Z⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
