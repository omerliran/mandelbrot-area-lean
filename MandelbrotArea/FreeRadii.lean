module

public import MandelbrotArea.FreeCharts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Enlarging a centered chart under a full return

The normalized radius R = |D| |g′(0)| is replaced by its square
root. Starting with any small disk gives charts with normalized
radius arbitrarily close to one.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Free

variable (h : Free a n g)
include h

public theorem pull (e : critical n a = 0) :
    ∃ u, Free a n u ∧ deriv g 0 = dyn a n * deriv u 0 ^ 2 := by
  obtain ⟨f,o,i,w,k⟩ := h.lifted e
  have b : AnalyticOnNhd ℂ (fun z ↦ f z - a) disk :=
    fun z hz ↦ (o z hz).sub analyticAt_const
  obtain ⟨u,v,c,y⟩ := square_chart b (fun _ s _ t x ↦ i s t (sub_left_injective x))
    (sub_eq_zero.mpr w)
  have l (z) (hz : z ∈ disk) : (quad a)^[n+1] (u z) = g (z^2) := by
    rw [iterate_succ_apply,quad,y _ hz,sub_add_cancel,k _ (disk_square hz)]
  have r : Charts a n _ (g '' disk) u g :=
    ⟨v,DiskMap.of_bij h.analytic h.inj.bijOn_image,c,l⟩
  refine ⟨u,⟨v.analytic,v.bij.injOn,c,?_,?_⟩,r.derivative⟩
  · intro z hz
    have m := y _ (Charts.neg_mem hz)
    rw [neg_sq,← y z hz] at m
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp m with s|s
    · have q := neg_eq_self.mp (v.bij.injOn (Charts.neg_mem hz) hz s)
      simp [q,c]
    exact s
  · rintro j hj ⟨z,hz,x⟩
    have t := l z hz
    rw [x,critical_eq j,← iterate_add_apply,Nat.add_comm,iterate_add_apply,
      iterate_succ_apply',← critical_eq n,e,show quad a 0 = a by simp [quad]] at t
    exact h.avoids j hj ⟨z^2,disk_square hz,t.symm.trans (critical_eq _ _).symm⟩

omit h in
public theorem radius (e : critical n a = 0) (v : ∀ j < n, critical j a ≠ 0)
    {s : ℝ} (l : s < 1) : ∃ u, Free a n u ∧ s < ‖dyn a n‖ * ‖deriv u 0‖ := by
  obtain ⟨g,d⟩ := exists_free v
  by_contra! k
  have y := norm_pos_iff.mpr (dyn_before_return v)
  have t := mul_pos y (norm_pos_iff.mpr d.deriv_ne)
  have u : 0 ≤ s := (t.trans_le (k _ d)).le
  have q (m : ℕ) (f) (h : Free a n f) : ‖dyn a n‖ * ‖deriv f 0‖ ≤ s^(2^m) := by
    induction m generalizing f with
    | zero => simpa using k f h
    | succ m ih =>
      obtain ⟨w,j,p⟩ := h.pull e
      have b := pow_le_pow_left₀ (by positivity) (ih _ j) 2
      rw [p,norm_mul,norm_pow,pow_succ (2:ℕ),pow_mul]
      exact le_trans (le_of_eq (by ring)) b
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one u l).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  exact t.not_ge (ge_of_tendsto lim (Eventually.of_forall (fun m ↦ q m g d)))

end Free

end
end MandelbrotArea.Periods.ReturnJet
