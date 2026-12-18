module

public import MandelbrotArea.SurgeryOneTail
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Whole-return contacts at varying periods have a uniform price
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

/-- The period, tower, source width and number of complete returns
may all change with the witness. The price does not use these data. -/
@[expose] public def mobile (c : ℂ) (q : ℕ) (s B : ℝ) :=
  ∃ U δ, Gate c q U δ ∧ ∃ m f, disk c q U δ m B f ∧
    ∃ w, ‖w‖ ≤ s ∧ ∃ i ≤ m, 0 < i ∧ point (f w) 0 (i*q) = 0

public theorem mobile.price (h : mobile c q s B) (u : c ∉ attracting) (b : 1 ≤ B) (l : s < 1) :
    ∃ V : ↑components, q ≤ period V ∧
      dist c (central V).val * jac V ≤ 2*B/thickness s := by
  obtain ⟨U,δ,buf,m,f,y,w,d,e⟩ := h
  obtain ⟨V,k,v,p⟩ := ((y.2.2.2 w (mem_ball_zero_iff.mpr (d.trans_lt l))).lands buf).mp e
  obtain ⟨j,r,t⟩ := remainder buf.period_pos' v m
  refine ⟨V,Nat.le_of_dvd (period_pos V) v,
    one_tail u p y.1 y.2.1 y.2.2.1 d l k.symm (zero_le_one.trans b) ?_⟩
  intro z a
  rw [t]
  exact ((y.2.2.2 z a).slope j r).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ b
      (show 1 ≤ m*q/period V from Nat.div_pos p (period_pos V)))

public theorem mobile.big (h : ∃ᶠ q in atTop, mobile c q s B)
    (u : c ∉ attracting) (b : 1 ≤ B) (l : s < 1) :
    {V : ↑components | dist c (central V).val * jac V ≤ 2*B/thickness s}.Infinite := by
  intro a
  have j := (a.eventually_all (p:=fun V q ↦ period V < q)).mpr
    (fun V _ ↦ eventually_gt_atTop (period V))
  obtain ⟨q,d,e⟩ := (h.and_eventually j).exists
  obtain ⟨V,k,v⟩ := d.price u b l
  exact (e V v).not_ge k

public theorem mobile.charts (h : ∃ᶠ q in atTop, mobile c q s B)
    (u : c ∉ attracting) (b : 1 ≤ B) (l : s < 1) :
    {V | Distortion.Chart c V (1/(4*(2*B/thickness s))) (16*π)}.Infinite := by
  have t := thickness_pos l
  exact (mobile.big h u b l).mono fun _ v ↦ chart_at_center u (by positivity) v

public theorem mobile.coverage (h : ∃ᶠ q in atTop, mobile c q s B)
    (u : c ∉ attracting) (b : 1 ≤ B) (l : s < 1) : Ample c := by
  have t := thickness_pos l
  apply Visits.infinite_scores (show 0 < (2*B/thickness s)^2 by positivity)
  exact (mobile.big h u b l).mono fun _ v ↦ pow_le_pow_left₀
    (mul_nonneg dist_nonneg (jac_pos _).le) v _

end Tower

end
end MandelbrotArea.Periods.Surgery
