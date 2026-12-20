module

public import MandelbrotArea.SurgeryRootFloorDerivativeLift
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
# Uniform bounds for simultaneous changes in the parameter and initial point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

variable {b : ℕ → ℝ}

public lemma derivative_near (p : 0 < R)
    (h : ∀ i ≤ n, 0 < b i ∧ ∀ z ∈ ball c (R/2),
      1 < b i * ‖deriv ((quad c)^[i]) z‖)
    (v : dist y c ≤ R/8)
    (u : 48*dist c a/R*(∑ i ∈ Finset.range (n+1), b i) ≤ 1/2) :
    1 < (2*b n)*‖deriv ((quad a)^[n]) y‖ := by
  obtain ⟨w,_,D,V⟩ := derivative_lift p h v u
  obtain ⟨t,H⟩ := h _ le_rfl
  have M : w ∈ ball c (R/2) := by
    rw [mem_ball]
    rw [div_mul_eq_mul_div,div_le_iff₀ p] at u
    linarith only [D,v,u,p]
  have Y := mul_le_mul_of_nonneg_right u (norm_nonneg (deriv ((quad c)^[n]) w))
  have L : ‖deriv ((quad c)^[n]) w‖ ≤ 2*‖deriv ((quad a)^[n]) y‖ := by
    linarith only [Y,V]
  exact (H w M).trans_le ((mul_le_mul_of_nonneg_left L t.le).trans_eq (by ring))

/-- One list of inverse derivative bounds works simultaneously in
both the parameter disk and the dynamical disk. -/
public theorem polydisk :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Clear c n r →
      ∃ b : ℕ → ℝ, (∑ i ∈ Finset.range (n+1), b i) ≤ K*weights c n ∧
        ∀ i ≤ n, 0 < b i ∧ ∀ a y : ℂ, K*weights c n*dist c a ≤ r^2 →
          dist y c ≤ r^2/8 → 1 < b i * ‖deriv ((quad a)^[i]) y‖ := by
  obtain ⟨A,t,H⟩ := simultaneous
  refine ⟨96*A,by linarith only [t],?_⟩
  intro c n r s h
  have R := sq_pos_of_pos h.pos
  obtain ⟨b,_,G,M⟩ := H s h
  refine ⟨fun i ↦ 2*b i,?_,?_⟩
  · rw [← Finset.mul_sum]
    linarith only [M,mul_pos (one_pos.trans_le t) (weights_pos c n)]
  intro i I
  refine ⟨mul_pos (by norm_num) (G i I).1,?_⟩
  intro a y J v
  have u := Finset.sum_le_sum_of_subset_of_nonneg (f:=b)
    (Finset.range_mono (Nat.succ_le_succ I))
    (fun j l _ ↦ (G j (Nat.le_of_lt_succ (Finset.mem_range.mp l))).1.le)
  refine derivative_near R (fun j l ↦ G j (l.trans I)) v ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ R]
  linarith only [J,mul_le_mul_of_nonneg_right (u.trans M)
    (dist_nonneg (x:=c) (y:=a))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
