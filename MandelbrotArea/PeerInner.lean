module

public import MandelbrotArea.PeerAnnulus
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
A simple zero with small slope and a zero-free punctured disk controls the full inner disk.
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
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Peers
variable {h F : ℂ → ℂ} {d M T : ℝ}

public lemma harnack (p : 0 < d) (l : 0 < L)
    (a₁ : AnalyticOnNhd ℂ F (ball a d)) (v : ∀ x ∈ ball a d, F x ≠ 0)
    (m : ∀ x ∈ ball a d, ‖F x‖ ≤ Real.exp L)
    (b : ‖F a‖ ≤ Real.exp (-15/8*L))
    (e : x ∈ ball a (d/128)) : ‖F x‖ ≤ Real.exp (-7/4*L) := by
  obtain ⟨G,u,_,w⟩ := a₁.exists_log v
  have r := mem_ball_self (x:=a) p
  rw [w _ r,Complex.norm_exp,Real.exp_le_exp] at b
  have y : 0 < L-(G a).re := by linarith only [b,l]
  have k (z) (t : z ∈ ball a d) : (G z-G a).re ≤ L-(G a).re := by
    have s := m z t
    rw [w _ t,Complex.norm_exp,Real.exp_le_exp] at s
    rw [Complex.sub_re]
    linarith only [s]
  have z := mem_ball.mp e
  rw [dist_comm] at z
  have q : x ∈ ball a d := ball_subset_ball (by linarith : d/128 ≤ d) e
  have t := from_real p y (f:=fun z ↦ G z-G a) (u.fun_sub analyticOnNhd_const) (sub_self _) k q
  have i : ‖G x - G a‖ ≤ (L-(G a).re)/32 := by
    apply t.trans
    rw [div_le_iff₀ (by linarith : 0 < d-dist a x)]
    linarith only [mul_lt_mul_of_pos_left z y,mul_pos p y]
  have r := (Complex.abs_re_le_norm (G x-G a)).trans i
  rw [Complex.sub_re,abs_le] at r
  rw [w _ q,Complex.norm_exp,Real.exp_le_exp]
  linarith only [b,l,r.2]

public lemma inner (p : 0 < d) (l : 0 < L)
    (s : AnalyticOnNhd ℂ F (ball a d)) (e : F a = 0)
    (h : ∀ y ∈ ball a d, F y = 0 → y = a)
    (u : ∀ y ∈ ball a d, ‖F y‖ ≤ Real.exp L)
    (v : deriv F a ≠ 0) (w : d * ‖deriv F a‖ ≤ Real.exp (-15/8*L))
    (t : x ∈ ball a (d/128)) : ‖F x‖ ≤ Real.exp (-7/4*L) := by
  let G (z : ℂ) := (d:ℂ)*dslope F a z
  have b (z) : ‖G z‖ = d * ‖dslope F a z‖ := by
    unfold G; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  have y : AnalyticOnNhd ℂ G (ball a d) :=
    fun z hz ↦ analyticAt_const.mul (s z hz).dslope
  have k (z) : (z-a) * dslope F a z = F z := by
    simpa only [smul_eq_mul,e,sub_zero] using sub_smul_dslope F a z
  have r (z) (hz : z ∈ ball a d) : G z ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr p.ne')
    by_cases g : z = a
    · rwa [g,dslope_same]
    intro q
    exact g (h _ hz (by rw [← k z,q,mul_zero]))
  have j (z) (hz : z ∈ ball a d) : ‖G z‖ ≤ Real.exp L := by
    rw [b,mul_comm,← le_div_iff₀ p]
    refine Complex.norm_dslope_le_div_of_mapsTo_ball s.differentiableOn ?_ hz
    intro i hi
    rw [e,mem_closedBall,dist_zero_right]
    exact u _ hi
  have a₀ := harnack p l y r j (by rwa [b,dslope_same]) t
  rw [← k x,norm_mul,← dist_eq_norm]
  rw [b] at a₀
  exact (mul_le_mul_of_nonneg_right (by linarith only [p,mem_ball.mp t] : dist x a ≤ d)
    (norm_nonneg _)).trans a₀

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
