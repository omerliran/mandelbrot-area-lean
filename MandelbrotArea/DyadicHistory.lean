module

public import MandelbrotArea.ReturnCurvature
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An itinerary in real critical values

The hypotheses are inequalities for the signed iterates at powers
of two. Every derivative bound is a conclusion of the induction.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

/-- The final value may be zero. Only the previous values must be positive. -/
@[expose] public def History (j : ℕ) (t : ℝ) :=
  ∀ i < j, 0 < p i t ∧ Ratio i t

@[expose] public def Itinerary (t : ℝ) :=
  ∀ i : ℕ, 0 < p i t ∧ p (i+1) t ≤ 42/100 * p i t

variable {j i : ℕ} {t : ℝ}

public theorem Itinerary.history (d : Itinerary t) (j : ℕ) : History j t :=
  fun i _ ↦ ⟨(d i).1,(d (i+1)).1.le,(d i).2⟩

public theorem History.mono (d : History j t) (b : i ≤ j) : History i t :=
  fun k hk ↦ d k (hk.trans_le b)

public theorem History.succ (d : History j t) (a : 0 < p j t) (r : Ratio j t) : History (j+1) t := by
  intro i l
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with f|rfl
  · exact d _ f
  · exact ⟨a,r⟩

public theorem History.control (d : History j t) (a : 0 < p j t) : Controlled j t := by
  induction j with
  | zero =>
    refine ⟨⟨⟨a,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
    · intro u hu; simp [m]
    · intro u hu; simp [e]
    · intro u hu; norm_num [e,m]
    · intro u hu v hv huv; simp [ξ,e,m]
    · simp [H,h]
    · intro u hu; simp [l]
    · intro u hu; norm_num [l,H,h,m]
    · intro u hu; norm_num [H,h,k]
  | succ j ih =>
    obtain ⟨b,r⟩ := d j (Nat.lt_succ_self _)
    exact (ih (d.mono (Nat.le_succ _)) b).double r a

public lemma History.previous (d : History (j+1) t) : Controlled j t ∧ Ratio j t :=
  ⟨(d.mono (Nat.le_succ _)).control (d j (Nat.lt_succ_self _)).1,(d j (Nat.lt_succ_self _)).2⟩

public theorem History.speed (d : History j t) : 0 < H j t := by
  cases j with
  | zero => simp [H,h]
  | succ j => exact d.previous.1.speed_next d.previous.2.nn

public theorem History.mixed (d : History j t) : 0 ≤ l j t 0 := by
  cases j with
  | zero => simp [l]
  | succ j => exact d.previous.1.mixed_next d.previous.2 start

public theorem History.slope (d : History j t) : 0 < m j t 0 := by
  cases j with
  | zero => simp [m]
  | succ j => exact d.previous.1.m_next d.previous.2 start

public theorem History.ratio_deriv (d : History j t) (a : 0 < p j t) (b : 0 ≤ p (j+1) t) :
    ∃ v, HasDerivAt (ratio j) v t ∧ 0 < v := by
  refine ⟨_,(p_deriv (j+1) t).fun_div (p_deriv j t) a.ne',
    div_pos (sub_pos.mpr ?_) (sq_pos_of_pos a)⟩
  have l := mul_lt_mul_of_pos_right ((d.control a).ratio_strict b) a
  rw [mul_right_comm, (d.control a).ratio_eq] at l
  exact l

public lemma p_continuous (j : ℕ) : Continuous (p j) :=
  continuous_iff_continuousAt.mpr fun t ↦ (p_deriv j t).continuousAt

public lemma negative_after {f : ℝ → ℝ} {a t v : ℝ} (s : a < t)
    (d : HasDerivAt f v a) (l : v < 0) :
    ∃ b ∈ Ioo a t, f b < f a := by
  obtain ⟨y,k,hy⟩ := ((d.tendsto_slope_zero_right.eventually_lt_const l).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr s)))).exists
  change 0 < y ∧ y < t-a at hy
  refine ⟨a+y,⟨by linarith,by linarith⟩,?_⟩
  rw [smul_eq_mul] at k
  exact sub_neg.mp (neg_of_mul_neg_right k (inv_pos.mpr hy.1).le)

public lemma final_crossing {f : ℝ → ℝ} {a t v : ℝ} (c : Continuous f) (s : a < t)
    (g : f a = 0) (d : HasDerivAt f v a) (l : v < 0) (p : 0 < f t) :
    ∃ b ∈ Ioo a t, f b = 0 ∧ ∀ x ∈ Ioc b t, 0 < f x := by
  obtain ⟨u,hu,neg⟩ := negative_after s d l
  have k := isCompact_Icc (a := u) (b := t) |>.inter_right (isClosed_eq c (continuous_const (y := 0)))
  have N : (Icc u t ∩ {x | f x = 0}).Nonempty := by
    obtain ⟨w,hw,hz⟩ := intermediate_value_Icc hu.2.le c.continuousOn
      (show (0:ℝ) ∈ Icc (f u) (f t) from ⟨neg.le.trans_eq g,p.le⟩)
    exact ⟨w,hw,hz⟩
  obtain ⟨b,⟨hb,e⟩,m⟩ := k.exists_isMaxOn N continuous_id.continuousOn
  change f b = 0 at e
  refine ⟨b,⟨hu.1.trans_le hb.1,hb.2.lt_of_ne (by rintro rfl; linarith)⟩,e,?_⟩
  intro x hx
  by_contra! v
  obtain ⟨w,hw,z⟩ := intermediate_value_Icc hx.2 c.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f t) from ⟨v,p.le⟩)
  exact (hx.1.trans_le hw.1).not_ge (m (show w ∈ Icc u t ∩ {x | f x = 0} from
    ⟨⟨hb.1.trans (hx.1.le.trans hw.1),hw.2⟩,z⟩))

end
end MandelbrotArea.Periods.Doubling
