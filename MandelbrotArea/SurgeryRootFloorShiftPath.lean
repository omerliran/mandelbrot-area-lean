module

public import MandelbrotArea.SurgeryRootFloorShiftVisible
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
# The full two-sided orbit and its coefficients
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

/-- Splice the inverse trajectory to the forward orbit at time zero. -/
@[expose] public def path (c x : ℂ) (Z : ℕ → ℂ) (t : ℤ) :=
  if t < 0 then Z (-t).toNat else point c x t.toNat

@[expose] public def coeff (c x : ℂ) (Z : ℕ → ℂ) (t : ℤ) :=
  if t < 0 then mulAt c (Z (-t).toNat) (-t).toNat else (mulAt c x t.toNat)⁻¹

public lemma path_pos (c x : ℂ) (Z : ℕ → ℂ) (n : ℕ) :
    path c x Z n = point c x n := by simp [path]

public lemma Past.path_neg (H : Past c x Z) (n : ℕ) :
    path c x Z (-(n:ℤ)) = Z n := by
  cases n with
  | zero => simpa [path,point] using H.base.symm
  | succ n => simp [path]; omega

public lemma coeff_pos (c x : ℂ) (Z : ℕ → ℂ) (n : ℕ) :
    coeff c x Z n = (mulAt c x n)⁻¹ := by simp [coeff]

public lemma coeff_neg (c x : ℂ) (Z : ℕ → ℂ) (n : ℕ) :
    coeff c x Z (-(n:ℤ)) = mulAt c (Z n) n := by
  cases n with
  | zero => simp [coeff,mulAt,orbit]
  | succ n => simp [coeff]; omega

public lemma by_side (t : ℤ) :
    (∃ n : ℕ, t = n) ∨ (∃ n : ℕ, t = -((n+1:ℕ):ℤ)) := by
  cases t with
  | ofNat n => exact Or.inl ⟨n,rfl⟩
  | negSucc n => exact Or.inr ⟨n,by omega⟩

public lemma Past.path_step (H : Past c x Z) (t : ℤ) :
    path c x Z (t+1) = quad c (path c x Z t) := by
  rcases by_side t with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [← Nat.cast_add_one,path_pos,path_pos,point_step]
  rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega,H.path_neg,H.path_neg,H.moves]

public lemma Past.path_orbit (H : Past c x Z) (t : ℤ) :
    path c x Z t ∈ orbitSet c := by
  rcases by_side t with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [path_pos]
    exact orbit_closed_forward (H.base ▸ H.stays 0) n
  rw [H.path_neg]
  exact H.stays _

end
end MandelbrotArea.Periods.Surgery.RootFloor
