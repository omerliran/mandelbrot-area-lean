module

public import MandelbrotArea.CrowdWindow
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
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Propagating a small upper bound across a concentric annulus.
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

open Complex.HadamardThreeLines

public lemma annulus (p : 0 < d) (u : 0 ≤ L)
    (s : AnalyticOnNhd ℂ F (ball a (2*d*Real.exp 120)))
    (outer : ∀ z ∈ ball a (2*d*Real.exp 120), ‖F z‖ ≤ Real.exp L)
    (inner : ∀ z ∈ ball a (d/128), ‖F z‖ ≤ Real.exp (-7/4*L))
    (y : x ∈ ball a (2*d)) : ‖F x‖ ≤ Real.exp (-3/2*L) := by
  let G (z : ℂ) := (x-a)*Complex.exp z + a
  have k (z) : dist (G z) a = dist x a * Real.exp z.re := by
    unfold G
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_exp]
  have m (z : ℂ) (w : z.re ≤ 120) : G z ∈ ball a (2*d*Real.exp 120) := by
    rw [mem_ball,k]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (mem_ball.mp y)
      (Real.exp_le_exp.mpr w) dist_nonneg (Real.exp_pos _)
  have v : AnalyticOnNhd ℂ (F ∘ G) (verticalClosedStrip (-8) 120) :=
    fun z hz ↦ (s _ (m z hz.2)).comp (analyticAt_const.mul
      (analyticAt_id.cexp) |>.add analyticAt_const)
  have b : verticalStrip (-8) 120 ⊆ verticalClosedStrip (-8) 120 :=
    preimage_mono Ioo_subset_Icc_self
  have o : IsClosed (verticalClosedStrip (-8) 120) :=
    isClosed_Icc.preimage Complex.continuous_re
  have h : DiffContOnCl ℂ (F ∘ G) (verticalStrip (-8) 120) :=
    ⟨v.differentiableOn.mono b,v.continuousOn.mono (closure_minimal b o)⟩
  have w : 256 ≤ Real.exp 8 := by
    have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 8
    rw [← Real.exp_nat_mul] at r
    norm_num at r
    exact r
  have j (z : ℂ) (e : z.re = -8) : G z ∈ ball a (d/128) := by
    rw [mem_ball,k,e,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    linarith only [mem_ball.mp y,mul_le_mul_of_nonneg_left w p.le]
  have t := norm_le_interp_of_mem_verticalClosedStrip' (l:=-8) (u:=120)
    (z:=0) (by norm_num) (by simp [verticalClosedStrip]) h
    ⟨Real.exp L,forall_mem_image.mpr (fun z hz ↦ outer _ (m z hz.2))⟩
    (fun z hz ↦ inner _ (j z hz)) (fun z hz ↦ outer _ (m z (le_of_eq hz)))
  rw [comp_apply,show G 0 = x by simp [G],← Real.exp_mul,← Real.exp_mul,← Real.exp_add,
    Complex.zero_re] at t
  exact t.trans (Real.exp_le_exp.mpr (by linarith only [u]))

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
