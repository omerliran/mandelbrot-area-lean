module

public import MandelbrotArea.SurgeryHorizonPreimage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A common critical-value disk avoiding precritical points of every depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


namespace Model

variable (d : Model c p n U W φ ψ f w)
include d

public lemma close (t : ‖z‖ < (1-‖mulAt c p (n+1)‖)/512) :
    z ∈ Renorm.disk ∧ ‖mobius (w^2) z‖ < ‖w‖ := by
  have k : ‖z‖ < 1 := by linarith only [t,d.lower]
  have a := mem_ball_zero_iff.mp (disk_square d.inside)
  have b := mem_ball_zero_iff.mp d.inside
  have y := mul_le_mul d.lower_w d.upper_w (by linarith only [d.unit]) (norm_nonneg _)
  have m : ‖w^2-z‖ < ‖w‖*(1-‖z‖) := by
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_pow]
    linarith only [y,t,mul_le_of_le_one_left (norm_nonneg z) b.le,d.unit]
  refine ⟨mem_ball_zero_iff.mpr k,?_⟩
  rw [mobius_def,norm_div,div_lt_iff₀ (norm_mobius_denom_pos a k)]
  apply m.trans_le
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg w)
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_one,norm_mul,RCLike.norm_conj]
  exact sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg _) a.le) _

public lemma last (b : z ∈ Renorm.disk) (r : ‖mobius (w^2) z‖ < ‖w‖)
    (a : AnalyticOnNhd ℂ g Renorm.disk) (u : MapsTo g Renorm.disk Renorm.disk)
    (v : g (w^2) = w^2) : ψ (g z) ≠ 0 := by
  intro y
  have e := d.source.bij.injOn (d.maps (u b)) Charts.center_mem
    ((d.lifts _ (u b)).trans (y.trans d.center.symm))
  have j : AnalyticOnNhd ℂ (f ∘ g) Renorm.disk := fun _ h ↦
    (d.analytic _ (u h)).comp (a _ h)
  have t := (j.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    ((d.maps.comp u).mono_right ball_subset_closedBall)
    (mem_ball_zero_iff.mp (disk_square d.inside)) (mem_ball_zero_iff.mp b)
  rw [comp_apply,comp_apply,v,d.marked,e,sub_zero,mul_zero,sub_zero,norm_one,one_mul] at t
  exact r.not_ge t

public theorem avoids (t : ‖z‖ < (1-‖mulAt c p (n+1)‖)/512) (j : ℕ) :
    (quad c)^[j] (tailChart c n U ψ z) ≠ 0 := by
  obtain ⟨b,r⟩ := d.close t
  obtain ⟨g,a,u,v,e⟩ := Circuit.lift d.toPull (j/(n+1))
  have m : j%(n+1) ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have q : j = j%(n+1)+j/(n+1)*(n+1) := by rw [mul_comm,Nat.mod_add_div]
  rw [q,iterate_add_apply,e _ b]
  rcases m.eq_or_lt with y|y
  · rw [y,d.toCharts.tail_equation (u b)]
    exact d.last b r a u v
  exact d.toCharts.track_nonzero y (u b)

end Model

end Horizon

end
end MandelbrotArea.Periods.Surgery
