module

public import MandelbrotArea.TransportStep
import Mathlib.Analysis.Complex.Schwarz
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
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
# Controlling the spatial derivative during translation
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

public theorem avoid (h : Chain a n f) (q : i < n) (l : z ∈ disk) :
    chart a f i z ≠ 0 := by
  have m := (h.sheet q).inj.deriv_ne_zero isOpen_ball l ((h.sheet q).analytic _ l)
  intro e
  rw [chart_step,deriv_comp _ (show DifferentiableAt ℂ (quad a) _ from
    (iterate_entire a 1 _ (mem_univ _)).differentiableAt)
    ((h.sheet q.le).analytic _ l).differentiableAt,e] at m
  exact m (by rw [show deriv (quad a) 0 = 0 from (return_derivatives a 0).1,zero_mul])

public lemma half_range (h : Sheet f) (l : ‖z‖ ≤ 1/4) :
    ‖f z-f 0‖ ≤ ‖deriv f 0‖/2 := by
  have v : ‖z‖ < 1 := by linarith
  refine (Univalent.growth h.analytic h.inj v).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr v))]
  have y : ‖z‖ ≤ (1-‖z‖)^2/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left y (norm_nonneg (deriv f 0))]

namespace ChainControl
variable (h : Chain a n f) (k : 0 < T) (bd : T*weights a n ≤ 1/160)
    (vt : ‖c-a‖ < T*‖deriv f 0‖)
include h k bd vt

public lemma translate (q : i ≤ n) (t : ‖z‖ < 1/8) :
    ∃ x, ‖x‖ ≤ 1/8+3*T*weights a i ∧ chart a f i x = (quad c)^[i] (f z + (c-a)) := by
  have s (j : ℕ) (l : j ≤ n) : 1/8+3*T*weights a j ≤ 1/4 := by
    linarith only [bd,mul_le_mul_of_nonneg_left (weights_mono a l) k.le]
  induction i with
  | zero =>
    have u := s 0 (Nat.zero_le _)
    rw [weights_zero,mul_one] at u
    obtain ⟨x,m,e⟩ := chart_shift h.initial.analytic h.initial.inj
      (z:=z) (h:=c-a) (s:=3*T) (by positivity) (by linarith) (by linarith)
    rw [weights_zero,mul_one]
    exact ⟨x,by linarith,e⟩
  | succ i ih =>
    obtain ⟨x,m,e⟩ := ih (by omega)
    have j := weight_pos (chain_regular h le_rfl) q
    have w : ‖x‖ + 3*T*weight a (i+1) ≤ 1/8+3*T*weights a (i+1) := by
      rw [weights_step,mul_add,← add_assoc]
      exact add_le_add m le_rfl
    obtain ⟨y,u,l⟩ := chart_shift (h.sheet q).analytic (h.sheet q).inj
      (by positivity) (w.trans (s _ q)) (small_step h q vt)
    refine ⟨y,u.trans w,?_⟩
    rw [l,chart_step,comp_apply,e,iterate_succ_apply',quad,quad]
    ring

public theorem derivative : ‖dyn c n‖ ≤ 8*‖dyn a n‖ := by
  let g (z : ℂ) := f z + (c-a)
  let F := (quad c)^[n] ∘ g
  let R := ‖deriv (chart a f n) 0‖
  have step (z : ℂ) (t : ‖z‖ < 1/8) : ‖F z-critical n a‖ ≤ R/2 := by
    obtain ⟨x,m,e⟩ := translate h k bd vt le_rfl t
    rw [show F z = chart a f n x from e.symm,← h.origin]
    exact half_range (h.sheet le_rfl) (by linarith)
  have b : MapsTo F (ball 0 (1/8)) (closedBall (F 0) R) := by
    intro z l
    rw [mem_closedBall,dist_eq_norm,← sub_sub_sub_cancel_right _ _ (critical n a)]
    exact (norm_sub_le _ _).trans (by
      linarith only [step z (mem_ball_zero_iff.mp l),step 0 (by norm_num)])
  have d (z : ℂ) (m : z ∈ disk) : HasDerivAt g (deriv f z) z :=
    (h.initial.analytic z m).differentiableAt.hasDerivAt.add_const _
  have aF : DifferentiableOn ℂ F (ball 0 (1/8)) := by
    intro z l
    exact ((iterate_entire c n _ (mem_univ _)).differentiableAt.comp z
      (d z (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp l).trans (by norm_num)))).differentiableAt
      ).differentiableWithinAt
  have e := Complex.norm_deriv_le_div_of_mapsTo_ball aF b (by norm_num)
  have y : HasDerivAt ((quad c)^[n]) (dyn c n) (g 0) := by
    rw [show g 0 = c by simp [g,h.point]]
    exact (state c c n).2
  unfold R at e
  rw [show deriv F 0 = dyn c n*deriv f 0 from (y.comp 0 (d _ Charts.center_mem)).deriv,
    norm_mul,h.slope,norm_mul] at e
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h.initial.regular)).mp
  linarith

end ChainControl

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
