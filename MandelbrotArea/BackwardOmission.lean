module

public import MandelbrotArea.BackwardTransport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Preventing the inverse from reaching the critical value at a small cost
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

public lemma missing (h : Pullback c w i R g) (d : c ∉ test (i+1))
    (e : ‖w‖ ≤ R/3) :
    ∃ p ∉ g '' disk, dist p c < (3*R/2)^2 := by
  by_contra! a
  have r := h.pos
  refine d (disk_attracts (z := 0) (r := 4*R/3) (R := 3*R/2)
    (by positivity) (by linarith) ?_)
  intro y hy
  have k : dist (quad c y) c < (3*R/2)^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hy) (norm_nonneg _) (by decide)
  obtain ⟨x,m,u⟩ : quad c y ∈ g '' disk := by
    by_contra f
    exact k.not_ge (a _ f)
  rw [iterate_succ_apply,← u,h.solves _ m,mem_closedBall,dist_zero_right]
  have v := inner r m
  linarith only [v,e,norm_add_le w ((R:ℂ)*x)]

public lemma avoids_value (h : Pullback c w i R g) (d : c ∉ test (i+1))
    (e : ‖w‖ ≤ R/3) (a2 : 2 ≤ a) (k : (a^2*R)^2 ≤ dist (g 0) c)
    (t : ‖x‖ < fraction a) : g x ≠ c := by
  obtain ⟨p,hp,v⟩ := missing h d e
  intro f
  have s := (show Sheet g from ⟨h.ana,h.inj⟩).opposite hp
    (t.trans (fraction_range a2).2)
  rw [f,dist_comm c] at s
  have j := stretch_mono (norm_nonneg _) t.le (fraction_range a2).2
  have y := stretch_pos (fraction_range a2).1.le (fraction_range a2).2
  have u := s.trans (mul_le_mul_of_nonneg_right j dist_nonneg)
  have b : dist (g 0) c ≤ (1+stretch (fraction a))*dist p c := by
    linarith only [u,dist_triangle (g 0) p c]
  exact k.not_gt ((b.trans_lt (mul_lt_mul_of_pos_left v (by positivity))).trans
    (fraction_small a2 h.pos))

public lemma avoids_from (h : Pullback c w k R g) (l : 0 < k)
    (a2 : 2 ≤ a) (b : a^2*R ≤ ‖g 0‖) (t : ‖x‖ < fraction a) :
    4*R/3 ≤ ‖g x‖ := by
  by_contra! q
  have s := (show Sheet g from ⟨h.ana,h.inj⟩).opposite (omit_origin h l)
    (t.trans (fraction_range a2).2)
  rw [dist_zero_right,dist_zero_right] at s
  exact (b.trans s).not_gt (fraction_post a2 h.pos t q)

end
end MandelbrotArea.Periods.Backward
