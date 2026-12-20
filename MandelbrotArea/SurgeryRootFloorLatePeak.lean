module

public import MandelbrotArea.SurgeryRootFloorLateLift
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
# A large signed partial sum after the last clear prefix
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

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

public theorem late_budget (v : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c a : ℂ} {k n : ℕ} {R : ℝ}, n ≤ k →
      weights c k*dist c a ≤ L*R → 0 < R →
      30*(ε*weights c k)*dist c a*Real.exp (3072*dist c a/R*weights c n) ≤ R/256 := by
  let ε := (30*L*Real.exp (3072*L)*256)⁻¹
  have p : 0 < ε := by unfold ε;positivity
  refine ⟨ε,p,?_⟩
  intro c a k n R l d g
  have A : 3072*dist c a/R*weights c n ≤ 3072*L := by
    rw [div_mul_eq_mul_div,div_le_iff₀ g]
    linarith only [d,mul_le_mul_of_nonneg_right (weights_mono c l) (dist_nonneg (x:=c) (y:=a))]
  calc
    _ ≤ 30*ε*(L*R)*Real.exp (3072*L) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr A) (Real.exp_pos _).le (by positivity)
      linarith only [mul_le_mul_of_nonneg_left d p.le]
    _ = _ := by unfold ε;field_simp

public theorem late_peak (v : 0 < L) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ {c a : ℂ} {k m n : ℕ} {r R A B δ y : ℝ}, Source c k r R A B δ →
      m ≤ n → n ≤ k → critical n a = 0 → weights c k*dist c a ≤ L*R →
      Clear c m y → C*weights c k*dist c a ≤ y^2 →
      ∃ i : ℕ, m ≤ i ∧ i ≤ n ∧ ε*weights c k < ‖partialSum c (i+1)‖ := by
  obtain ⟨ε,p,G⟩ := late_budget v
  obtain ⟨C,t,F⟩ := final_linear p
  refine ⟨ε,C,p,t,?_⟩
  intro c a k m n r R A B δ y Ω g l e d Y X
  have q : 0 < dist c a := dist_pos.mpr (fun h ↦ Ω.returns.no_center n (h.symm ▸ e))
  have W := weights_mono c (g.trans l)
  obtain ⟨x,z,w⟩ := F Ω.returns.exceptional_mem.2 Y q
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W (zero_le_one.trans t)) q.le).trans X)
  by_contra! s
  obtain ⟨u,U,M⟩ := late_lift Ω (mul_pos p (weights_pos _ _)) q g l z
    (w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W p.le) q.le))
    s (G l d Ω.clear.pos)
  exact Ω.clear.avoids n l u (mem_ball.mpr (by linarith only [M,Ω.clear.pos])) (U.trans e)

end
end MandelbrotArea.Periods.Surgery.RootFloor
