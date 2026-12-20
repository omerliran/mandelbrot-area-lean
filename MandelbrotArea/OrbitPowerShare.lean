module

public import MandelbrotArea.OrbitPowerRestart
public import MandelbrotArea.LocalCubicReturn
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Return time shares and a spatial correction
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

open LocalCubic LocalCubic.Rate Ramified.Landing.FullPull
variable {θ D E : ℝ}


public lemma power_share (p : 0 < m) (l : m ≤ n) :
    LocalCubic.share m n^exponent ≤ LocalCubic.share m n^2 := by
  have q : (2:ℝ) ≤ exponent := by
    rw [exponent]
    linarith only [fraction_limits.1]
  simpa only [Real.rpow_two] using
    Real.rpow_le_rpow_of_exponent_ge (share_pos p (p.trans_le l)) (share_one p l) q

public lemma power_room (p : 0 < m) (v : m ≤ k) (w : m ≤ n-k) :
    LocalCubic.share m n + LocalCubic.share m n^exponent ≤ LocalCubic.share m k := by
  have e : k < n := by omega
  have l := p.trans_le v
  have t := share_pos p (l.trans e)
  have y := share_mul m n l
  rw [share_sub e] at y
  have a := mul_le_mul_of_nonneg_left (share_mono n w) (share_pos p l).le
  linarith only [power_share p (v.trans e.le),y,a,
    mul_le_mul_of_nonneg_right (share_anti m l e.le) t.le]

public lemma power_compare (u : 0 < k) (t : 0 < n)
    (p : LocalCubic.share m k^exponent ≤ 256*D) (h : 256*E < LocalCubic.share m n^exponent) :
    E < LocalCubic.share k n^exponent*D := by
  have a := share_pos u t
  have g := mul_le_mul_of_nonneg_left p (Real.rpow_pos_of_pos a exponent).le
  rw [← Real.mul_rpow a.le (show 0 ≤ LocalCubic.share m k by unfold LocalCubic.share;positivity),
    mul_comm (LocalCubic.share k n),share_mul _ _ u] at g
  linarith only [h,g]

public lemma near_rate (s : Safe c n θ) (y : Visits.Near c n n k) :
    speed c θ k ≤ (27/4)*speed c θ n := by
  rcases eq_or_ne (critical k c) (critical n c) with e|e
  · exact (Rate.equal_segment s y.1 e).trans
      (le_mul_of_one_le_left s.speed_pos.le (by norm_num))
  have d := dist_pos.mpr e
  have f := Rate.segment_bound s y.1 d (fun j w ↦ y.2 _ (by omega))
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  apply le_of_mul_le_mul_left _ d
  linarith only [f]

public lemma nearby_distance {x₀ y₀ : ℂ} (q : 0 ≤ B) (p : 0 ≤ A) (j : 256*A ≤ 1)
    (t : 2*B ≤ A) (f : dist x₀ y₀ ≤ 8*A*dist y₀ c) :
    (1+17*B)*dist x₀ c ≤ (1+17*A)*dist y₀ c := by
  have K : dist x₀ c ≤ (1+8*A)*dist y₀ c := by
    linarith only [f,dist_triangle x₀ y₀ c]
  refine (mul_le_mul_of_nonneg_left K (by positivity : 0 ≤ 1+17*B)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 1+8*A by positivity),
    mul_le_mul_of_nonneg_right j p,p]

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
