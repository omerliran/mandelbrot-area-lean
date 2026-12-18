module

public import MandelbrotArea.RouteTransport
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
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
# Transport of a nonzero ratio on a punctured disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g h : ℂ → ℂ} {H : ↑components}

@[expose] public def zone := {u : ℂ | u ≠ 0 ∧ ‖u‖ < 8}
@[expose] public def band := {u : ℂ | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 4}

public lemma band_zone (m : u ∈ band) : u ∈ zone :=
  ⟨norm_pos_iff.mp (one_pos.trans_le m.1),m.2.trans_lt (by norm_num)⟩

public lemma exp_zone (m : z ∈ ball (-40:ℂ) 42) : Complex.exp z ∈ zone := by
  have x := mem_ball.mp m
  rw [dist_eq_norm] at x
  have d := Complex.abs_re_le_norm (z-(-40))
  norm_num at d
  have l : z.re < 1+1 := by
    rw [abs_le] at d
    norm_num at x
    linarith
  refine ⟨Complex.exp_ne_zero _,?_⟩
  rw [Complex.norm_exp]
  apply (Real.exp_lt_exp.mpr l).trans
  rw [Real.exp_add]
  nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]

public lemma log_disk (m : u ∈ band) : Complex.log u ∈ closedBall (-40:ℂ) (167/4) := by
  have e : Real.log ‖u‖ ≤ 3/2 := by
    rw [Real.log_le_iff_le_exp (one_pos.trans_le m.1),show (3:ℝ)/2 = 1+1/2 by ring,Real.exp_add]
    exact m.2.trans (by nlinarith [Real.exp_one_gt_d9,Real.add_one_le_exp (1/2)])
  rw [mem_closedBall,dist_eq_norm]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  norm_num [Complex.log_re,Complex.log_im]
  have d := abs_le.mp ((Complex.abs_arg_le_pi u).trans Real.pi_le_four)
  nlinarith [Real.log_nonneg m.1,d.1,d.2]

/-- A uniform lower estimate travels all the way around the puncture. -/
public theorem transport (b : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f zone →
      (∀ z ∈ zone, f z ≠ 0) → (∀ z ∈ zone, f z ≠ 1) →
      1 ≤ B*‖f 1‖ → ∀ u ∈ band, 1 ≤ K*‖f u‖ := by
  obtain ⟨K,e,h⟩ := FewHits.across 0 835 b
  refine ⟨K,e,fun f a n j l u m ↦ ?_⟩
  have t : FewHits (f ∘ Complex.exp) (-40) 42 0 := by
    refine ⟨fun z v ↦ (a _ (exp_zone v)).comp analyticAt_id.cexp,∅,le_rfl,?_⟩
    intro z v p
    exact (p.elim (n _ (exp_zone v)) (j _ (exp_zone v))).elim
  have w : (0:ℂ) ∈ closedBall (-40) (167/4) := by
    simpa using (log_disk (u := 1) (by norm_num [band]))
  have q := h t (fun _ v ↦ n _ (exp_zone v)) (by norm_num : (0:ℝ) < 1/20)
    (r := 167/4) (by norm_num) (by norm_num) w (log_disk m) (by simpa using l)
  simpa [Complex.exp_log (band_zone m).1] using q

end
end MandelbrotArea.Periods.Ramified
