module

public import MandelbrotArea.BasinPull
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Near-maximal trapping disks

If a full pullback always expanded the conformal radius by a
factor k greater than one, the radii could not stay bounded.
At a nearly maximal disk the critical coordinate can therefore
be controlled directly by the multiplier.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

namespace BasinDisk

variable (d : BasinDisk c p n g V)
include d

public lemma expand (h : Phase c p n) {k : ℝ} (small : k*‖mulAt c p (n+1)‖ < 1) :
    (∃ f U, BasinDisk c p n f U ∧ k*‖deriv g 0‖ < ‖deriv f 0‖) ∨
    (∃ U φ ψ w, Pull c p n U V φ ψ w ∧
      2*‖w‖ ≤ k*‖mulAt c p (n+1)‖*(1+‖w‖^2) ∧
      (w = 0 → ‖deriv φ 0‖ ≤ k*‖deriv ψ 0‖)) := by
  rcases d.pull h with ⟨f,U,a,e⟩|⟨U,φ,ψ,w,y⟩
  · left
    refine ⟨f,U,a,?_⟩
    rw [← e,← mul_assoc]
    exact mul_lt_of_lt_one_left a.pos small
  obtain ⟨f,a,m,v⟩ := rebase y.source y.inside
  have s := m.trans y.src
  have t : MapsTo ((quad c)^[n+1]) U V := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := y.source.bij.surjOn hx
    rw [y.equation _ hz]
    exact y.target.bij.mapsTo (disk_square hz)
  by_cases l : k*‖deriv g 0‖ < ‖deriv f 0‖
  · exact Or.inl ⟨_,_,d.enlarge a s y.nested t,l⟩
  have r := le_of_not_gt l
  refine Or.inr ⟨_,_,_,_,y,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ d.pos).mp
    rw [← y.radius a d.chart s d.at_zero]
    linarith [mul_le_mul_of_nonneg_left r
      (mul_nonneg (norm_nonneg (mulAt c p (n+1))) (by positivity : 0 ≤ 1+‖w‖^2))]
  · intro z
    rw [v,rebase_radius d.chart y.target (disk_square y.inside) (d.at_zero.trans y.dst.symm),
      z] at r
    simpa using r

end BasinDisk

namespace Phase
variable (h : Phase c p n)
include h

public lemma controlled {k : ℝ} (l : 1 < k) (small : k*‖mulAt c p (n+1)‖ < 1) :
    ∃ U V φ ψ w, Pull c p n U V φ ψ w ∧ (∀ x ∈ V, Approaches c p (n+1) x) ∧
      2*‖w‖ ≤ k*‖mulAt c p (n+1)‖*(1+‖w‖^2) ∧
      (w = 0 → ‖deriv φ 0‖ ≤ k*‖deriv ψ 0‖) := by
  obtain ⟨g,V,d⟩ := h.initial
  by_contra! bad
  have b (i : ℕ) {f W} (e : BasinDisk c p n f W) :
      k^i*‖deriv f 0‖ ≤ 2*‖p‖+2 := by
    induction i generalizing f W with
    | zero => simpa using e.bound h.cycle.mem
    | succ i ih =>
      rcases e.expand h small with ⟨v,D,m,t⟩|⟨U,φ,ψ,w,y,r,z⟩
      · rw [pow_succ,mul_assoc]
        exact (mul_le_mul_of_nonneg_left t.le (pow_nonneg (by linarith : 0 ≤ k) _)).trans (ih m)
      · obtain ⟨u,v⟩ := bad _ _ _ _ _ y e.basin r
        exact (v.not_ge (z u)).elim
  obtain ⟨i,t⟩ := (tendsto_pow_atTop_atTop_of_one_lt l).eventually
    (eventually_gt_atTop ((2*‖p‖+2)/‖deriv g 0‖)) |>.exists
  exact (b i d).not_gt ((div_lt_iff₀ d.pos).mp t)

public lemma almost_in {k : ℝ} (l : 1 < k) (small : k*‖mulAt c p (n+1)‖ < 1) :
    ∃ U V φ ψ w, Pull c p n U V φ ψ w ∧ (∀ x ∈ V, Approaches c p (n+1) x) ∧
      2*‖w‖ ≤ k*‖mulAt c p (n+1)‖*(1+‖w‖^2) := by
  obtain ⟨U,V,φ,ψ,w,d,b,t,_⟩ := h.controlled l small
  exact ⟨U,V,φ,ψ,w,d,b,t⟩

public lemma almost {k : ℝ} (l : 1 < k) (small : k*‖mulAt c p (n+1)‖ < 1) :
    ∃ U V φ ψ w, Pull c p n U V φ ψ w ∧
      2*‖w‖ ≤ k*‖mulAt c p (n+1)‖*(1+‖w‖^2) := by
  obtain ⟨U,V,φ,ψ,w,d,_,t⟩ := h.almost_in l small
  exact ⟨U,V,φ,ψ,w,d,t⟩

public lemma multiplier_lt : ‖mulAt c p (n+1)‖ < 1 := by
  obtain ⟨μ,t,j⟩ := h.cycle.derivative
  rw [t.unique (state _ _ _).2] at j
  exact j

public theorem small :
    ∃ U V φ ψ w, Pull c p n U V φ ψ w ∧ ‖w‖ ≤ ‖mulAt c p (n+1)‖ := by
  let r := ‖mulAt c p (n+1)‖
  have u : r < 1 := h.multiplier_lt
  have t : 0 ≤ r := norm_nonneg _
  have v : 0 < 1 + r^2 := by positivity
  have l : 1 < 2 / (1+r^2) := (one_lt_div v).mpr (by nlinarith)
  have e : 2 / (1+r^2) * r < 1 := by
    rw [div_mul_eq_mul_div,div_lt_one v]
    nlinarith [sq_pos_of_pos (sub_pos.mpr u)]
  obtain ⟨U,V,φ,ψ,w,y,b⟩ := h.almost l e
  refine ⟨_,_,_,_,_,y,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ v] at b
  by_contra! f
  have a := mem_ball_zero_iff.mp y.inside
  have i := mul_pos (sub_pos.mpr f) (sub_pos.mpr
    ((mul_le_of_le_one_right t a.le).trans_lt u))
  unfold r at *
  nlinarith

end Phase

end
end MandelbrotArea.Periods.ReturnJet
