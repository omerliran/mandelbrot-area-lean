module

public import MandelbrotArea.RealSigns
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The largest central return in parent coordinates

Use every multiple of the new period. A central visit need not
realize the supremum. The final difference of the two orbits is
bounded by twice that supremum.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Window

variable (W : Window) (s : ℂ) (m k i : ℕ)

@[expose] public def centralVisit := (W.F s)^[(m+1)*k] 0
@[expose] public def track := (W.F s)^[i+1] (W.centralVisit s m k)
@[expose] public def spread := ‖W.track s m k i - W.Z s i‖
@[expose] public def reach := ⨆ n : ℕ, ‖W.centralVisit s m n‖

public lemma Z_eq : W.Z s i = (W.F s)^[i+1] 0 := by
  rw [← W.spine_sq,zero_pow (by decide : 2 ≠ 0),Z]

public lemma track_next :
    W.track s m k (i+1) = W.flat s (W.track s m k i ^ 2) := by
  rw [track,iterate_succ_apply',F,track]

public lemma Z_last : W.Z s m = W.centralVisit s m 1 := by rw [Z_eq,centralVisit,mul_one]

public lemma track_last : W.track s m k m = W.centralVisit s m (k+1) := by
  rw [track,centralVisit,centralVisit,Nat.mul_succ,add_comm ((m+1)*k),← iterate_add_apply]

public lemma critical_visit :
    (quad (W.param s))^[W.q*(m+1)*k] 0 = W.r * W.centralVisit s m k := by
  rw [mul_assoc,← mul_zero W.r,W.orbit_blocks,centralVisit]

public lemma critical_track :
    (quad (W.param s))^[W.q*(i+1)+W.q*(m+1)*k] 0 = W.r * W.track s m k i := by
  rw [iterate_add_apply,critical_visit,W.orbit_blocks,track]

public lemma critical_position :
    (quad (W.param s))^[W.q*(i+1)] 0 = W.r * W.Z s i := by
  rw [← mul_zero W.r,W.orbit_blocks,Z_eq]

end Window

public structure Visits (W : Window) (s : ℂ) (m : ℕ) : Prop extends Annulus W s m where
  stays : 0 ∈ W.little (W.param s)
  aligned : Aligned (W.param s) W.q (W.q*(m+1))

namespace Visits

variable {W : Window} {s : ℂ} {m i : ℕ} (v : Visits W s m)
include v

public lemma all (n : ℕ) : ‖(W.F s)^[n] 0‖ ≤ 3 := by
  have h := W.mem_phase.mp (v.stays n)
  rw [← mul_zero W.r,W.orbit_blocks,norm_mul,mul_comm (3:ℝ)] at h
  exact (mul_le_mul_iff_right₀ W.pos_r).mp h

public lemma track_norm (k i : ℕ) : ‖W.track s m k i‖ ≤ 3 := by
  rw [Window.track,Window.centralVisit,← iterate_add_apply]
  exact v.all _

public lemma track_sq (k i : ℕ) : ‖W.track s m k i ^ 2‖ ≤ 12 := by
  rw [norm_pow]
  nlinarith [v.track_norm k i,norm_nonneg (W.track s m k i)]

public lemma reaches (k : ℕ) : ‖W.centralVisit s m k‖ ≤ W.reach s m :=
  le_ciSup (f := fun n ↦ ‖W.centralVisit s m n‖)
    ⟨3,by rintro _ ⟨n,rfl⟩; exact v.all _⟩ k

public lemma reach_nn : 0 ≤ W.reach s m := (norm_nonneg _).trans (v.reaches 0)

public lemma finish (k : ℕ) : W.spread s m k m ≤ 2 * W.reach s m := by
  rw [Window.spread,Window.track_last,Window.Z_last]
  exact (norm_sub_le _ _).trans ((add_le_add (v.reaches _) (v.reaches _)).trans_eq
    (two_mul _).symm)

public lemma sum_bound (k : ℕ) (p : i < m) :
    49/50 * (‖W.Z s i‖ + W.reach s m) ≤ ‖W.Z s i + W.track s m k i‖ := by
  have l : W.reach s m ≤ 50/49 * ‖W.Z s i + W.track s m k i‖ - ‖W.Z s i‖ := by
    apply ciSup_le
    intro n
    have h := v.aligned (i+1) (Nat.succ_pos _) (Nat.mul_lt_mul_of_pos_left
      (Nat.succ_lt_succ p) W.qp) k n
    rw [W.critical_track,W.critical_position,W.critical_visit,← mul_add,norm_mul,norm_mul,norm_mul] at h
    apply (mul_le_mul_iff_right₀ W.pos_r).mp
    linarith
  linarith

public lemma square_bound {a : ℝ} (p : 0 < a)
    (h : ∀ k, a*‖W.centralVisit s m k‖^2 ≤ 2*W.reach s m) :
    a*W.reach s m ≤ 2 := by
  rcases eq_or_lt_of_le v.reach_nn with l|l
  · rw [← l,mul_zero]; norm_num
  have u : W.reach s m ^ 2 ≤ 2*W.reach s m/a :=
    (Real.le_sqrt l.le (by positivity)).mp (ciSup_le fun k ↦
      Real.le_sqrt_of_sq_le ((le_div_iff₀ p).mpr (by rw [mul_comm]; exact h k)))
  apply (mul_le_mul_iff_left₀ l).mp
  linarith [(le_div_iff₀ p).mp u]

end Visits

end
end MandelbrotArea.Periods.Renorm
