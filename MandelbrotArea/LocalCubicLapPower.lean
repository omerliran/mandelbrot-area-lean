module

public import MandelbrotArea.LocalCubicLapOrbit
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

/-!
# The multiplier exponent at a delayed return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

public lemma safe (a : Phase c p m) (t : 0 < T) (v : T ≤ 1)
    (d : T^(m+1) ≤ ‖mulAt c p (m+1)‖) (n : ℕ) :
    Safe c n T := by
  refine ⟨t,v,?_⟩
  intro j _ y e
  rcases le_or_gt 1 ‖mulAt c y j‖ with b|b
  · exact (pow_le_one₀ t.le v).trans b
  have u : 0 < j := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,show mulAt c y 0 = 1 from rfl,norm_one] at b
    exact b.false
  have h : Attracts c y j := ⟨u,e,_,(state _ _ _).2,b⟩
  exact Rate.common h a.cycle t d

/-- With at most q laps a delayed return controls the q-th
power of the multiplier, uniformly in the period. -/
public theorem power (a : Phase c p m) (b : 0 < q) (j : Delayed c n q)
    (d : n+1 ≤ q*(m+1)) :
    ‖mulAt c p (m+1)‖^q ≤ 4096*(q:ℝ)^3*‖dyn c (n+1)‖ := by
  rcases (norm_nonneg (mulAt c p (m+1))).eq_or_lt with v|v
  · rw [← v,zero_pow b.ne']
    positivity
  let t := ‖mulAt c p (m+1)‖ ^ (((m+1:ℕ):ℝ)⁻¹)
  have l : 0 < t := Real.rpow_pos_of_pos v _
  have u : t ≤ 1 := Real.rpow_le_one v.le a.multiplier_lt.le (by positivity)
  have e : t^(m+1) = ‖mulAt c p (m+1)‖ :=
    Real.rpow_inv_natCast_pow v.le (Nat.succ_ne_zero _)
  have r := safe a l u e.le (n+1)
  have h := j.lower b r
  rw [← e,← pow_mul,Nat.mul_comm,← speed_mul r,← mul_assoc]
  exact (pow_le_pow_of_le_one l.le u d).trans
    (le_mul_of_one_le_left (pow_pos l _).le h)

public theorem depth (a : Phase c p m) (b : 0 < q) (j : Delayed c n q)
    (v : 512*‖mulAt c p (m+1)‖ ≤ 1) (e : critical n c ≠ 0) :
    ‖mulAt c p (m+1)‖^q ≤ 4096*(q:ℝ)^3*‖dyn c (n+1)‖ :=
  power a b j ((residue a v j e).trans (Nat.mul_le_mul_left q
    (Nat.mod_lt n (Nat.succ_pos m))))

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
