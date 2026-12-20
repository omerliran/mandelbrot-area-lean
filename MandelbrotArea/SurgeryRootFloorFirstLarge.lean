module

public import MandelbrotArea.SurgeryRootFloorSpeedGap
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
# A single split for the whole suffix of the orbit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
variable {q : ℕ} {K : ℝ}

@[expose] public def Controlled (c x : ℂ) (n : ℕ) (A : ℝ) :=
  ∀ i ≤ n, ‖dyn c i‖ ≤ A * ‖deriv ((quad c)^[i]) x‖

/-- Before the first large logarithmic derivative, all the earlier
iterates satisfy one uniform distortion bound. -/
public theorem initial_control (b : 1 ≤ B) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ {c x : ℂ} {r : ℝ} {n : ℕ}, Clear c n r →
      dist x c ≤ r^2 → (∀ j < n, ∀ w, dist w c ≤ 2*r^2 → r^2*speed c j w ≤ B) →
      Controlled c x n A := by
  obtain ⟨A,a,H⟩ := RootFloor.transfer b
  refine ⟨2*A,by linarith only [a],?_⟩
  intro c x r n h X T i l
  apply le_trans _ (mul_le_mul_of_nonneg_right (show A ≤ 2*A by linarith only [a])
    (norm_nonneg _))
  apply H h.pos X
  intro z Z
  have p := sq_pos_of_pos h.pos
  have v := one_pos.trans_le b
  have L : r^2/(16*B) ≤ r^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [p,mul_le_mul_of_nonneg_left b p.le]
  have J (w) (W : w ∈ ball z (r^2/(16*B))) : dist w c ≤ 2*r^2 := by
    linarith only [mem_ball.mp W,L,Z,dist_triangle w z c]
  apply inject_slow (by positivity)
  · exact fun j u w W ↦ h.strict (u.trans_le l) (by
      linarith only [J w W,p] : dist w c ≤ 1000*r^2)
  intro j u w W
  rw [div_mul_eq_mul_div,div_le_one (by positivity)]
  linarith only [T j (u.trans_le l) w (J w W),v]

/-- At the first obstruction to that estimate we shorten the entire
suffix at once. All later orders use this same split. -/
public theorem first_large (t : 1 ≤ K) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ {c x : ℂ} {r : ℝ} {n : ℕ}, c ∉ attracting →
      Clear c n r → dist x c ≤ r^2 →
      Controlled c x n A ∨ ∃ j k, j+1+k = n ∧ Controlled c x j A ∧
        4 ≤ 2*‖(quad c)^[j] x‖*‖deriv ((quad c)^[j]) x‖ ∧
        GapAt c k K (dist ((quad c)^[j+1] x) c) := by
  obtain ⟨C,b,H⟩ := LastDisk.large
  let B := max C (Punctures.cost 2 K + 1)
  obtain ⟨A,a,G⟩ := initial_control (b.trans (le_max_left C (Punctures.cost 2 K + 1)))
  refine ⟨A,a,?_⟩
  intro c x r n s h X
  by_cases J : ∃ j < n, ∃ w, dist w c ≤ 2*r^2 ∧ B < r^2*speed c j w
  · let j := Nat.find J
    obtain ⟨l,w,W,T⟩ := Nat.find_spec J
    change j < n at l
    change B < r^2*speed c j w at T
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n from l)
    have U : Clear c j r := ⟨h.pos,fun i u ↦ h.free i (u.trans l)⟩
    refine .inr ⟨j,k,e.symm,G U X ?_,?_,speed_gap h e.symm X W t
      ((le_max_right ..).trans_lt T)⟩
    · intro i z y Y
      exact le_of_not_gt (fun v ↦ Nat.find_min J z ⟨z.trans l,y,Y,v⟩)
    have p := sq_pos_of_pos h.pos
    have D := H s h l X (by linarith only [W,p] : dist w c ≤ 33*r^2)
      ((le_max_left ..).trans_lt T)
    have V : 1 < ‖deriv ((quad c)^[j]) x‖*r := by
      apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) h.pos.le)
      rwa [one_pow,mul_pow]
    have Y := h.lower s l (by linarith only [X,p] : dist x c ≤ 300*r^2)
    linarith only [V,mul_le_mul_of_nonneg_right Y (norm_nonneg (deriv ((quad c)^[j]) x))]
  push Not at J
  exact .inl (G h X J)

end
end MandelbrotArea.Periods.Surgery.RootFloor
