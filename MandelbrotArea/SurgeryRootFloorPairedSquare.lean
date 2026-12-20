module

public import MandelbrotArea.SurgeryRootFloorShieldDisk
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
# Comparing the subsequent positions of two close visits
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

public lemma near_square (e : 0 < ε) (u : ε ≤ 1)
    (g : dist (1:ℂ) (y/x) < ε) (v : ‖x‖ ≤ A) :
    ‖y^2-x^2‖ ≤ 3*ε*A^2 := by
  have X : x ≠ 0 := by
    intro l
    rw [l,div_zero,dist_zero_right,norm_one] at g
    exact u.not_gt g
  have f := g.le
  rw [dist_comm,dist_eq_norm,div_sub_one X,norm_div,div_le_iff₀ (norm_pos_iff.mpr X)] at f
  have k := (norm_nonneg _).trans v
  have z : ‖y+x‖ ≤ 3*A := by
    linarith only [norm_add_le y x,norm_sub_norm_le y x,f,
      mul_le_mul_of_nonneg_right u (norm_nonneg x),v]
  rw [show y^2-x^2=(y-x)*(y+x) by ring,norm_mul]
  exact (mul_le_mul (f.trans (mul_le_mul_of_nonneg_left v e.le)) z
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- If coverage fails, the squares of all close positions move
together on a common parameter disk defined using the dynamics alone. -/
public theorem paired_square (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {k i j : ℕ}, Shielded c k B → i < j → j ≤ k →
        ‖critical i c‖ ≤ T*‖critical k c‖ →
        dist (critical j c) (critical i c) ≤ δ*‖critical k c‖ →
        ∀ a ∈ closedBall c (‖critical k c‖^2/(A*weights c k)),
          ‖critical (j+1) a - critical (i+1) a‖ ≤ ε*‖critical k c‖^2 := by
  obtain ⟨A,u,H⟩ := shield_disk b t
  refine ⟨A,u,?_⟩
  intro ε v
  have p := one_pos.trans_le t
  let η := min 1 (ε/(12*T^2))
  have y : 0 < η := by unfold η;positivity
  obtain ⟨δ,d,F⟩ := uniform_flat s f b t (by norm_num : (1:ℝ)/2 < 1) y
  refine ⟨δ,d,?_⟩
  intro k i j h l z m g a X
  obtain ⟨R,P⟩ := H s.exceptional_mem.2 h
  have V := (F h l z m g).2 a (closedBall_subset_closedBall R X)
  have M := near_square y (min_le_left ..) V (P a X i (l.le.trans z) m)
  have G : η*(12*T^2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  change ‖critical j a^2 + a - (critical i a^2 + a)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  linarith only [M,mul_le_mul_of_nonneg_right G (sq_nonneg ‖critical k c‖)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
