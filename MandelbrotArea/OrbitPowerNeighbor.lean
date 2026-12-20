module

public import MandelbrotArea.OrbitPowerMiss
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The first inverse disk with a moving radius
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

open LocalCubic LocalCubic.Rate Ramified.Landing.FullPull
variable {θ D E : ℝ}

namespace Miss
variable (L : Miss c m n R θ)
include L

public lemma tiny (v : Visits.Near c n n k) :
    dist (critical k c) (critical n c) ≤ 16*speed c θ n*R := by
  linarith only [(Rate.neighbors L.safe v).2.2,
    mul_le_mul_of_nonneg_left L.twice (L.safe.speed_pos.le)]

public lemma neighbor_close (v : Visits.Near c n n k) : Close c m k R θ := by
  have t := power_room L.start (L.first_time v) (L.length v)
  have d := L.tiny v
  have y : dist (critical k c) c ≤ 33/16*R := by
    linarith only [L.twice,d,dist_triangle (critical k c) (critical n c) c,
      mul_lt_mul_of_pos_right L.small L.pos]
  have w := mul_le_mul (near_rate L.safe v) y dist_nonneg
    (mul_nonneg (by norm_num) L.safe.speed_pos.le)
  unfold Close
  linarith only [w,d,dist_triangle (critical k c) (critical n c) c,L.distance,
    mul_le_mul_of_nonneg_right t L.pos.le,mul_le_mul_of_nonneg_right L.bad.le L.pos.le,
    mul_nonneg L.safe.speed_pos.le L.pos.le]

public lemma factor (v : Visits.Near c n n k) :
    speed c θ n < (1-LocalCubic.share (n-k) n)^exponent*speed c θ k := by
  have u := L.first_time v
  rw [← share_sub v.1]
  exact power_compare (L.start.trans_le u) L.time (L.before k v.1 u (L.neighbor_close v)) L.bad

public lemma half (v : Visits.Near c n n k) : LocalCubic.share (n-k) n ≤ 1/2 := by
  by_contra! u
  have a : 0 < 1-LocalCubic.share (n-k) n := by
    rw [← share_sub v.1]
    exact share_pos (L.start.trans_le (L.first_time v)) L.time
  have Y := Real.rpow_le_rpow a.le
    (show 1-LocalCubic.share (n-k) n ≤ 1/2 by linarith only [u]) exponent_pos.le
  rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow,exponent_id] at Y
  linarith only [L.factor v,near_rate L.safe v,
    mul_le_mul_of_nonneg_right Y ((L.safe.weaken v.1.le).speed_pos.le)]

public lemma distinct (v : Visits.Near c n n k) :
    0 < dist (critical k c) (critical n c) := by
  have t := L.factor v
  rw [← share_sub v.1] at t
  apply dist_pos.mpr
  intro e
  have Z := L.start.trans_le (L.first_time v)
  have W := Real.rpow_le_one (share_pos Z L.time).le (share_one Z v.1.le) exponent_pos.le
  linarith only [t,Rate.equal_segment L.safe v.1 e,
    mul_le_mul_of_nonneg_right W ((L.safe.weaken v.1.le).speed_pos.le)]

end Miss

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
