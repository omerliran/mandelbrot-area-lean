module

public import MandelbrotArea.SurgeryRootFloorRecordCharge
public import MandelbrotArea.SurgeryHarnack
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
# Logarithmic speed on a disk free of preimages
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

variable {H b α β γ : ℝ}

variable {l q p : ℕ}

/-- On any smaller disk, the logarithmic derivative of an
earlier iterate is controlled by a bound at the terminal step. -/
public theorem free_speed (t : 1 ≤ T) (p : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c z : ℂ} {m : ℕ} {d : ℝ},
      c ∉ attracting → ‖dyn c (m+1)‖ ≤ 1 → 0 < d →
      (∀ i ≤ m, ∀ x, (quad c)^[i] x = 0 → (T+η)*d ≤ dist x c) →
      dist z c ≤ T*d → d*Rescaling.speed c m z ≤ C := by
  let A := LastDisk.width
  have a : 1 ≤ A := LastDisk.width_one
  have a₀ := one_pos.trans_le a
  let δ := min η 1 / 8
  have e : 0 < δ := by unfold δ;positivity
  have u : 8*δ ≤ η := by unfold δ;linarith only [min_le_left η 1]
  have v : δ ≤ 1 := by unfold δ;linarith only [min_le_right η 1]
  obtain ⟨C,b,H⟩ := collar_speed (le_mul_of_one_le_right a₀.le t) e (√scaleCost)
  refine ⟨A*C,one_le_mul_of_one_le_of_one_le a b,?_⟩
  intro c z m d s E o G Z
  let r := √(d/A)
  have l : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have D : d = A*r^2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ a₀.ne']
  have S : Collar c (m+1) (A*T) δ r := by
    refine ⟨le_mul_of_one_le_right a₀.le t,v,e,l,?_⟩
    intro i I x X
    apply le_trans _ (G i (by omega) x X)
    rw [D,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [u,mul_le_mul_of_nonneg_left a p.le]
  have W : dist z c ≤ (A*T+3*δ)*r^2 := by
    rw [D] at Z
    linarith only [Z,mul_pos e (sq_pos_of_pos l)]
  obtain ⟨x,⟨i,I,X⟩,Y⟩ := first_root s m
  have M : d ≤ scaleCost*‖critical m c‖^2 :=
    (le_mul_of_one_le_left o.le (by linarith only [t,p] : 1 ≤ T+η)).trans
      ((G i I x X).trans Y)
  have J := root_input le_rfl le_rfl M (r:=√d) (by rw [Real.sq_sqrt o.le,one_mul,one_mul])
  rw [one_mul,one_mul] at J
  have R₀ : r ≤ √d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt o.le,D]
    exact le_mul_of_one_le_left (sq_nonneg _) a
  have L₀ : r^2*Rescaling.speed c m z ≤ C := by
    by_contra! w
    have g := H s S (Nat.lt_succ_self _) W w
    rw [(state c c m).2.deriv,mul_comm] at g
    exact g.not_ge ((mul_le_mul_of_nonneg_right R₀ (norm_nonneg (dyn c m))).trans
      (J.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) E)))
  rw [D,mul_assoc]
  exact mul_le_mul_of_nonneg_left L₀ a₀.le

end
end MandelbrotArea.Periods.Surgery.RootFloor
