module

public import MandelbrotArea.SurgeryRootFloorBlocked
public import MandelbrotArea.SurgeryRootFloorRecordRepeat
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
# Controlled early revisits near an unshielded minimum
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


/-- At an unshielded failure, either some early modulus is strictly
smaller by a definite fraction or a controlled visit is very close
to the target in the complex plane. -/
public theorem unshielded_repeat (m : ℕ) (a : 1 ≤ K) (p : 0 < η) :
    ∃ B ε : ℝ, 1 ≤ B ∧ 0 < ε ∧ 6*ε ≤ 1 ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ¬ Shielded c n B →
        (∃ i : ℕ, 2^m*i ≤ n ∧ ‖critical i c‖+2*(ε*‖critical n c‖) < ‖critical n c‖) ∨
        (∃ i : ℕ, 2^m*i ≤ n ∧ timed c i ≤ 36^m*timed c n ∧
          dist (critical i c) (critical n c) < η*‖critical n c‖) := by
  obtain ⟨ε,u,v,Y⟩ := timed_clearance m p
  obtain ⟨B,l,H⟩ := access_shield (2^m) a u (by linarith only [v])
  refine ⟨B,ε,l,u,v,?_⟩
  intro c s f
  filter_upwards [H s f] with n q k g
  by_contra! h
  have r : 0 < (2:ℕ)^m := by positivity
  have b : n+1 ≤ 2^m*(n/2^m+1) := Nat.lt_mul_div_succ n r
  have z (i : ℕ) (l : i < n/2^m+1) : 2^m*i ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ l)).trans (Nat.mul_div_le ..)
  exact q k g _ b (level_access u v (fun i l ↦ h.1 i (z i l))
    (Y s b (fun i l ↦ h.2 i (z i l))))

end
end MandelbrotArea.Periods.Surgery.RootFloor
