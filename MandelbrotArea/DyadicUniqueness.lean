module

public import MandelbrotArea.DyadicExistence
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
# Uniqueness and shrinking intervals

Positivity of the derivative of each successive quotient holds
until the denominator vanishes. Thus admissible finite parameter
ranges are intervals. Their widths decrease geometrically.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

variable {a b t : ℝ} {j : ℕ}

/-- No sign assumption on the numerator is needed here. -/
public lemma quotient_strict (d : ∀ x ∈ Icc a b, History j x)
    (v : ∀ x ∈ Icc a b, 0 < p j x) :
    StrictMonoOn (ratio j) (Icc a b) := by
  have g (x : ℝ) (hx : x ∈ Icc a b) := (p_deriv (j+1) x).fun_div (p_deriv j x) (v x hx).ne'
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx ↦ (g _ hx).continuousAt.continuousWithinAt)
  intro x hx
  have y := interior_subset hx
  have h := (d x y).control (v x y)
  have w : 0 < 1+ratio j x := (mul_pos h.pos (h.slope _ finish)).trans_le h.endpoints.2.2.2
  have s : ratio j x*H j x < H (j+1) x := by
    linarith [h.increase,mul_pos w h.speed]
  rw [(g x y).deriv]
  apply div_pos (sub_pos.mpr ?_) (sq_pos_of_pos h.pos)
  have l := mul_lt_mul_of_pos_right s h.pos
  rw [mul_right_comm,h.ratio_eq] at l
  exact l

public theorem between (d : History j a) (v : History j b)
    (a1 : 0 < p j a) (b1 : 0 < p j b) :
    ∀ x ∈ Icc a b, History j x ∧ 0 < p j x := by
  induction j with
  | zero =>
    intro x hx
    exact ⟨fun i k ↦ False.elim (Nat.not_lt_zero i k),lt_of_lt_of_le a1
      (show p 0 a ≤ p 0 x by simpa [p,G] using hx.1)⟩
  | succ j ih =>
    have l := ih (d.mono (Nat.le_succ _)) (v.mono (Nat.le_succ _))
      d.previous.1.pos v.previous.1.pos
    have q := quotient_strict (fun x hx ↦ (l x hx).1) (fun x hx ↦ (l x hx).2)
    intro x hx
    obtain ⟨h,r⟩ := l x hx
    have p1 : 0 < ratio j a := div_pos a1 d.previous.1.pos
    have p2 := (v.previous.1.fraction v.previous.2).2
    have z := hx.1.trans hx.2
    have k : 0 < ratio j x := p1.trans_le (q.monotoneOn (left_mem_Icc.mpr z) hx hx.1)
    have e := (q.monotoneOn hx (right_mem_Icc.mpr z) hx.2).trans p2
    have u := (mul_pos k r).trans_eq (h.control r).ratio_eq
    exact ⟨h.succ r ⟨u.le,(div_le_iff₀ r).mp e⟩,u⟩

public theorem width (ab : a ≤ b) (d : History j a) (v : History j b)
    (a1 : 0 < p j a) (b1 : 0 < p j b) : b-a ≤ (3/4)^j*b := by
  have s : MonotoneOn (fun x ↦ p j x - (14/25)^j*x) (Icc a b) := by
    apply rise
    intro x hx
    refine ⟨_,(p_deriv j x).fun_sub ((hasDerivAt_id' x).const_mul _),?_⟩
    simpa using (sub_nonneg.mpr (between d v a1 b1 x hx).1.min_speed)
  have t := s (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  dsimp at t
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (14/25:ℝ)^j by positivity)).mp
  rw [mul_right_comm ((3/4:ℝ)^j),← mul_pow,show (3/4:ℝ)*(14/25)=42/100 by norm_num]
  linarith [v.height]

private theorem ordered (d : Itinerary a) (v : Itinerary b) (l : a ≤ b) : b ≤ a := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const b
  rw [zero_mul] at h
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto tendsto_const_nhds h
    (Eventually.of_forall fun j ↦ width l (d.history j) (v.history j) (d j).1 (v j).1))

public theorem Itinerary.unique (d : Itinerary a) (v : Itinerary b) : a = b :=
  (le_total a b).elim (fun h ↦ le_antisymm h (ordered d v h))
    (fun h ↦ le_antisymm (ordered v d h) h)

public theorem unique_itinerary : ∃! t, Itinerary t := by
  obtain ⟨t,q⟩ := exists_itinerary
  exact ⟨t,q,fun _ h ↦ h.unique q⟩

public theorem unique_covered :
    ∃! t : ℝ, Itinerary t ∧ (-(t:ℂ)) ∈ exceptional ∧ Ample (-(t:ℂ)) := by
  obtain ⟨t,q⟩ := exists_itinerary
  exact ⟨t,⟨q,q.coverage⟩,fun _ h ↦ h.1.unique q⟩

end
end MandelbrotArea.Periods.Doubling
