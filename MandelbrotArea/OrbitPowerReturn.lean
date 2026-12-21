module

public import MandelbrotArea.OrbitPowerSecond
public import MandelbrotArea.LocalCubicReturn
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Subcubic bounds in first return units
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

open LocalCubic LocalCubic.Rate Ramified.Landing.FullPull
variable {θ D E : ℝ}


public theorem Miss.impossible (L : Miss c m n R θ) : False := by
  obtain ⟨k,v⟩ := nearest c n L.time
  obtain ⟨i,w⟩ := nearest c n (Nat.sub_pos_of_lt v.1)
  let d := dist (critical i c) (critical n c)
  let r := dist (critical k c) (critical n c)
  let b := LocalCubic.share (n-k) n
  have u : 0 < b := share_pos (Nat.sub_pos_of_lt v.1) L.time
  have g : 0 < d := (L.distinct v).trans_le (v.2 _ (w.1.trans_le (Nat.sub_le _ _)))
  have a : b ≤ 1/2 := L.half v
  have e := Rate.segment_bound L.safe v.1 g w.2 u (by linarith only [a])
  apply conflict (r:=r) u (by linarith only [a]) g _ (L.second v w.1)
  have D : 0 < speed c θ k := (L.safe.weaken v.1.le).speed_pos
  have j : 0 < (1+b)^2*(r+b*d) := by
    have : 0 < r := L.distinct v
    positivity
  apply lt_of_mul_lt_mul_right _ D.le
  exact (e.trans_lt (mul_lt_mul_of_pos_left (L.factor v) j)).trans_eq (by ring)

public theorem delay_corrected (s : Safe c n θ) (v : Delay c m R θ)
    (p : 0 < R) (u : 0 < m) (l : m ≤ n) (w : Close c m n R θ) :
    LocalCubic.share m n^exponent ≤ 256*speed c θ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! b
    exact Miss.impossible (θ:=θ) (c:=c) (m:=m) (n:=n) (R:=R)
      ⟨s,v,p,u,l,w,b,fun i a ↦ ih i a (s.weaken a.le)⟩

public theorem delay_rate (s : Safe c n θ) (v : Delay c m R θ) (p : 0 < R)
    (u : 0 < m) (l : m ≤ n) (w : dist (critical n c) c ≤ R) :
    LocalCubic.share m n^exponent ≤ 256*speed c θ n := by
  by_contra! b
  have a := share_pos u (u.trans_le l)
  have Y : LocalCubic.share m n^exponent ≤ LocalCubic.share m n :=
    (power_share u l).trans (by nlinarith only [a,share_one u l])
  apply b.not_ge
  apply delay_corrected s v p u l
  unfold Close
  linarith only [w,mul_le_mul_of_nonneg_left w s.speed_pos.le,
    mul_le_mul_of_nonneg_right Y p.le,mul_lt_mul_of_pos_right b p,
    mul_nonneg s.speed_pos.le p.le]

public theorem corrected_rate (s : Safe c n θ) (v : LocalCubic.Prefix c m R)
    (p : 0 < R) (u : 0 < m) (l : m ≤ n) (w : Close c m n R θ) :
    LocalCubic.share m n^exponent ≤ 256*speed c θ n :=
  delay_corrected s (delay_of_prefix v p) p u l w

public theorem local_rate (s : Safe c n θ) (v : LocalCubic.Prefix c m R) (p : 0 < R)
    (u : 0 < m) (t : 0 < n) (w : dist (critical n c) c ≤ R) :
    LocalCubic.share m n^exponent ≤ 256*speed c θ n :=
  delay_rate s (delay_of_prefix v p) p u (v.time t (by linarith only [w,p])) w

/-- Derivative estimate in units of the first return to an enlarged disk. -/
public theorem rate_return (s : Safe c (n+1) θ) (u : 0 < m)
    (h : ∀ i : ℕ, i+1 < m → 16*‖critical n c‖ ≤ ‖critical i c‖) :
    ((m:ℝ)/(n+1))^exponent ≤ 256*speed c θ (n+1) := by
  have v : LocalCubic.Prefix c m (‖critical n c‖^2) := by
    rintro (_|i) p j
    · omega
    rw [Gap.square_distance]
    linarith only [pow_le_pow_left₀ (by positivity) (h i j) 2]
  simpa only [LocalCubic.share,Nat.cast_add,Nat.cast_one] using
    local_rate s v (sq_pos_of_pos (norm_pos_iff.mpr s.avoids)) u (Nat.succ_pos n) (Gap.square_distance c n).le

/-- Let X_j = f^j(0). If there is no visit |X_j| < 16|X_p| for
0 < j < m, then |(f^p)'(c)| ≥ (m/p)^exponent/256. -/
public theorem local_return (s : NoShort c (n+1)) (u : 0 < m)
    (h : ∀ i : ℕ, i+1 < m → 16*‖critical n c‖ ≤ ‖critical i c‖) :
    ((m:ℝ)/(n+1))^exponent ≤ 256*‖dyn c (n+1)‖ := by
  simpa only [Rate.speed_one] using rate_return (Rate.safe_one s) u h

/-- In particular the radius factor of the earlier visit is absolute,
independent of how small a fraction of the orbit is requested. -/
public theorem early (s : NoShort c (n+1)) (u : 0 < m)
    (d : 256*‖dyn c (n+1)‖ < ((m:ℝ)/(n+1))^exponent) :
    ∃ i : ℕ, i+1 < m ∧ ‖critical i c‖ < 16*‖critical n c‖ := by
  by_contra! h
  exact d.not_ge (local_return s u h)

public theorem earlier_fraction (s : NoShort c (n+1)) (u : 0 < m)
    (d : 256*(m:ℝ)^exponent*‖dyn c (n+1)‖ < 1) :
    ∃ i : ℕ, m*(i+1) < n+1 ∧ ‖critical i c‖ < 16*‖critical n c‖ := by
  classical
  have t : ∃ i : ℕ, ‖critical i c‖ < 16*‖critical n c‖ :=
    ⟨n,by linarith only [LocalCubic.radius_pos s]⟩
  let j := Nat.find t
  refine ⟨j,?_,Nat.find_spec t⟩
  have V := local_return (m:=j+1) s (Nat.succ_pos _)
    (fun i e ↦ le_of_not_gt (Nat.find_min t (show i < j by omega)))
  by_contra! h
  have W : 1 ≤ ((↑(j+1:ℕ):ℝ)/(n+1))*(m:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast h
  have G := Real.one_le_rpow W exponent_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity)] at G
  linarith only [G,d,mul_le_mul_of_nonneg_right V (show 0 ≤ (m:ℝ)^exponent by positivity)]

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
