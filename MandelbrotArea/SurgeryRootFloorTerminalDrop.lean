module

public import MandelbrotArea.SurgeryRootFloorRootDistance
public import MandelbrotArea.SurgeryRootFloorHalfLimit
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
# A finite interval gain forces a terminal drop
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

open Renorm.Expansion Renorm.Julia Renorm.Contraction
variable {u v b t : ℝ} {h q l : ℕ}

/-- If the total drop over an interval is larger than a fixed
multiple of 4 to the length, a specified fraction survives in
the final step. No derivative restriction enters this statement. -/
public theorem terminal_drop :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {m n : ℕ} {T : ℝ}, c ∈ exceptional →
      2 ≤ m → m ≤ n → 1 ≤ T → (quad c)^[n] x = 0 →
      (∀ z ∈ zeros c (m-1), C*4^(n-m)*T*dist x c ≤ dist z c) →
      ∀ z ∈ zeros c (n-1), T*dist x c ≤ dist z c := by
  obtain ⟨B,b,H⟩ := half_limit
  refine ⟨192*B,by linarith only [b],?_⟩
  intro c x m n T s u l t X f
  let d := T*dist x c
  let R := 192*B*4^(n-m)*d
  have G (i) (v : i < m) z (Z : (quad c)^[i] z = 0) : R ≤ dist z c := by
    unfold R d
    rw [← mul_assoc _ T]
    exact f z ⟨i,by omega,Z⟩
  have p : 0 < dist x c := dist_pos.mpr fun w ↦ by
    rw [w,← critical_eq] at X
    exact LocalSize.no_zero s.2 n X
  have q : 0 < d := mul_pos (one_pos.trans_le t) p
  have w : 1 ≤ (4:ℝ)^(n-m) := one_le_pow₀ (by norm_num)
  have g : 8*d ≤ R := by
    unfold R
    apply mul_le_mul_of_nonneg_right _ q.le
    linarith only [one_le_mul_of_one_le_of_one_le b w]
  have a : 0 < R := by linarith only [g,q]
  rintro z ⟨j,v,Z⟩
  by_contra! e
  have h : m ≤ j := by
    by_contra! r
    exact e.not_ge (le_trans (by change d ≤ R; linarith only [g,q]) (G j r z Z))
  have F := after_prefix s h (by omega : j < n) X Z
  have W (y) (Y : dist y c ≤ d) :
      dist ((quad c)^[m] y) ((quad c)^[m] c) < 8*B/R*(2*d) := by
    rw [dist_eq_norm]
    exact local_variation a ((iterate_entire c m).mono (subset_univ _)) (H s u a G)
      (by linarith only [g]) (mem_ball.mpr (by linarith only [q,Y]))
  have D : dist ((quad c)^[m] x) ((quad c)^[m] z) < 32*B*d/R := by
    rw [show 32*B*d/R = 8*B/R*(2*d)+8*B/R*(2*d) by ring]
    exact (dist_triangle_right _ _ ((quad c)^[m] c)).trans_lt
      (add_lt_add (W x (le_mul_of_one_le_left p.le t)) (W z e.le))
  have M := F.trans_lt (mul_lt_mul_of_pos_left D (by positivity))
  rw [← mul_div_assoc,lt_div_iff₀ a] at M
  unfold R at M
  linarith only [M]

end
end MandelbrotArea.Periods.Surgery.RootFloor
