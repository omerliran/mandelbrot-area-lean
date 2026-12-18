module

public import MandelbrotArea.CriticalEnergy
public import MandelbrotArea.CubicCenter
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A center's last derivative gives a definite orbit clearance

If zero first returns at n+1, the inverse of the last n steps on the
largest disk centered at zero avoiding the preceding orbit cannot contain
the image of a closest preceding point. This gives an absolute lower
bound on the product of the clearance and the last derivative.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n i j k l q : ℕ} {R r B δ L C A t : ℝ}
  {I J : Finset ℕ}

open Expansion Julia Envelope Recurrence Rigidity.Moving

public structure FirstHit (c : ℂ) (n : ℕ) : Prop where
  hit : critical n c = 0
  earlier : ∀ i < n, critical i c ≠ 0

public lemma central_hit (H : ↑components) : FirstHit (central H) (period H-1) := by
  have h := index_spec (central H)
  rw [index,central_spec] at h
  exact ⟨h.1,h.2⟩

namespace FirstHit
variable (h : FirstHit c n)
include h

public lemma regular : dyn c n ≠ 0 := dyn_before_return h.earlier

public lemma turn (j : ℕ) : (quad c)^[n] (critical (j+1) c) = critical j c := by
  rw [stage,show j+1+n = n+1+j by omega,← stage,← stage,h.hit]
  simpa only [iterate_one,quad,zero_pow (show 2 ≠ 0 by decide),zero_add] using
    (critical_eq j c).symm

public lemma lower (m : Near c n n j) :
    1 ≤ 4 * ‖critical j c‖ * ‖dyn c n‖ := by
  let R := ‖critical j c‖
  have a : 0 < R := norm_pos_iff.mpr (h.earlier _ m.1)
  have u : Isolated c n R :=
    ⟨a,fun i l ↦ by simpa only [h.hit,dist_zero_right] using m.2 i l⟩
  obtain ⟨g,s⟩ := u.pull (Nat.zero_le n)
  have d : critical (j+1) c ∉ g '' disk := by
    rintro ⟨w,b,e⟩
    have y := s.1.solves _ b
    rw [Nat.sub_zero,e,h.turn,h.hit,zero_add] at y
    have t := congrArg norm y
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le] at t
    exact (mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp b)).ne t.symm
  have t : ‖deriv g 0‖ / 4 ≤ dist (critical (j+1) c) (g 0) :=
    le_of_not_gt fun q ↦ d (koebe_quarter s.1.ana s.1.inj (mem_ball.mpr q))
  rw [s.origin h.regular (Nat.zero_le n),s.2,orbitRadius,show dyn c 0 = 1 from rfl,
    norm_one,mul_one,dist_eq_norm] at t
  have e : critical (j+1) c - critical 0 c = critical j c ^ 2 := add_sub_cancel_right _ c
  rw [e,norm_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (norm_pos_iff.mpr h.regular)] at t
  apply le_of_mul_le_mul_left _ a
  unfold R at *
  linarith only [t]

public lemma clear : clearance c n (1/(4*‖dyn c n‖)) := by
  intro i l
  obtain ⟨j,b⟩ := nearest c n (show 0 < n by omega)
  have d := norm_pos_iff.mpr h.regular
  have v : ‖critical j c‖ ≤ ‖critical i c‖ := by
    simpa only [h.hit,dist_zero_right] using b.2 i l
  exact ((div_le_iff₀ (by positivity : 0 < 4*‖dyn c n‖)).mpr
    (by linarith only [h.lower b])).trans v

public lemma separated : Isolated c n (1/(4*‖dyn c n‖)) := by
  have d := norm_pos_iff.mpr h.regular
  exact ⟨by positivity,fun i l ↦ by rw [h.hit,dist_zero_right]; exact h.clear _ l⟩

public lemma inner : Inner c n (1/(4*‖dyn c n‖)) (1/8) :=
  ⟨h.separated,by norm_num,by rw [h.hit,norm_zero]; linarith⟩

public theorem earlier_derivative (l : i < n) :
    ‖dyn c i‖ ≤ 16 * ‖critical i c‖ * ‖dyn c n‖^2 := by
  obtain ⟨g,v⟩ := h.separated.pull l.le
  have e := v.quarter l
  have d := norm_pos_iff.mpr h.regular
  rw [v.origin h.regular l.le,orbitRadius,div_le_iff₀ d,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at e
  linarith only [e]

end FirstHit

end
end MandelbrotArea.Periods.Renorm.Visits
