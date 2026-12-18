module

public import MandelbrotArea.RootPhase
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Improving a separating disk using the earlier critical values

For a critical value close to the marked preimage the earlier
orbit stays uniformly away from zero on the scale given by the
square root of the disk radius. This creates a new separating disk.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace RootChart
variable (h : RootChart c x n R)
include h

public lemma offset (l : i < n) : R ≤ ‖(quad c)^[i] x‖^2 + dist c x := by
  have a : (quad c)^[n-(i+1)] ((quad c)^[i+1] x) = 0 := by
    rw [← iterate_add_apply,Nat.sub_add_cancel l,h.land]
  have b : (quad c)^[i+1] x ≠ x := fun d ↦
    h.before (show n-(i+1)<n by omega) (by rwa [d] at a)
  have e := h.space _ (Nat.sub_le n (i+1)) _ a b
  rw [← dist_eq_norm] at e
  apply e.trans
  have y := dist_triangle ((quad c)^[i+1] x) c x
  rw [iterate_succ_apply',quad,dist_eq_norm _ c,add_sub_cancel_right,norm_pow] at y
  rwa [iterate_succ_apply',quad]

public lemma prior (b : c ∈ ball x (R/1000000000)) (l : i < n) :
    R ≤ 8 * ‖critical i c‖^2 := by
  have d := h.phase_near l b
  rw [← critical_eq,dist_eq_norm] at d
  have q : ‖(quad c)^[i] x‖ ≤ 2 * ‖critical i c‖ := by
    linarith only [d,norm_sub_norm_le ((quad c)^[i] x) (critical i c),
      norm_sub_rev (critical i c) ((quad c)^[i] x)]
  linarith only [h.offset l,mem_ball.mp b,h.pos,pow_le_pow_left₀ (norm_nonneg _) q 2]

public theorem enlarge (b : 0 < B) (u : clearance c n B) :
    RootChart c x n (B/(4*‖mulAt c x n‖)) := by
  have p := norm_pos_iff.mpr h.regular
  refine ⟨by positivity,h.land,h.regular,?_⟩
  obtain ⟨g,m,k⟩ := Visits.land b h.land (fun i l ↦ by rw [dist_zero_right]; exact u i l)
  have y := m.slope Charts.center_mem
  rw [k] at y
  intro i l z v w
  by_contra! t
  have d : z ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [k,mem_ball,dist_eq_norm]
    rw [lt_div_iff₀ (by positivity)] at t
    rw [lt_div_iff₀ (by norm_num)]
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [t,y]
  obtain ⟨q,e,rfl⟩ := koebe_quarter m.ana m.inj d
  rcases l.eq_or_lt with a|a
  · subst i
    have f := m.solves _ e
    rw [v,zero_add] at f
    have l := (mul_eq_zero.mp f.symm).resolve_left (Complex.ofReal_ne_zero.mpr b.ne')
    exact w (by rwa [l])
  have f := m.slope e
  rw [mulAt,precritical_zero a v,norm_zero,zero_mul] at f
  exact b.ne f

end RootChart

end
end MandelbrotArea.Periods.Renorm.Visits
