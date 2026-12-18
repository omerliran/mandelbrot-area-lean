module

public import MandelbrotArea.ClusterRegion
public import MandelbrotArea.LogPerturb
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
# Large logarithmic variation is impossible for a separated cluster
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
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

open LevelLog
open Complex (exp)
variable {s : ℂ → ℝ} {h : ℂ → ℂ}

namespace Region
variable (d₀ : Region a R g j n s h)
include d₀

public theorem no_window (b : LevelLog.Window h a (R/4) z U) : False := by
  let V := sectionOf h U z
  have v : V ⊆ closedBall a (R/4) := inter_subset_left.trans b.sub
  have w : V ⊆ ball a R := v.trans (closedBall_subset_ball (by linarith only [d₀.pos]))
  have e := b.section_props
  have q := d₀.fast e.2 v (fun _ m ↦ LevelLog.Window.upper m) b.small
  have p (y) (m : y ∈ V) := (d₀.group y (w m)).initial
    (d₀.small_value (w m) (LevelLog.Window.upper m))
  obtain ⟨Y,d,t⟩ := chosen_route e.1 e.2 p (d₀.ana.continuousOn.mono w) (d₀.scale.mono w)
    (fun _ m ↦ d₀.size _ (w m)) q
  have l : AnalyticOnNhd ℂ (fun z ↦ z-Y z) V := analyticOnNhd_id.fun_sub d.ana
  have u : AnalyticOnNhd ℂ (fun z ↦ z-g z) V :=
    analyticOnNhd_id.fun_sub (d₀.ana.mono w)
  have eq (y) (m : y ∈ V) (k : exp (h y) = 1) : y-g y = 0 := by
    have r := d₀.gap _ (w m)
    rw [k,sub_self,norm_zero,zero_mul,dist_eq_norm] at r
    exact norm_eq_zero.mp r
  have less (y) (m : y ∈ V) (k : 1/16 ≤ ‖exp (h y)-1‖) : ‖(y-Y y)-(y-g y)‖ < ‖y-g y‖ := by
    rw [sub_sub_sub_cancel_left,← dist_eq_norm,← dist_eq_norm,dist_comm (g y),d₀.gap _ (w m)]
    linarith only [t _ m,mul_le_mul_of_nonneg_right k (sq_nonneg (s y)),sq_nonneg (s y)]
  obtain ⟨y,i,x,m,hy,hx,ne⟩ := b.two l u eq less
  exact ne (d.unique i m (sub_eq_zero.mp hy).symm (sub_eq_zero.mp hx).symm)

public theorem narrow (k : g a = a) (x : ℂ) (m : x ∈ ball a (R/4/10^13)) :
    64 * dist x (g x) < (s x)^2 := by
  have v := mem_ball_self (x:=a) d₀.pos
  have r := d₀.gap _ v
  rw [k,dist_self] at r
  have p := sq_pos_of_pos (d₀.group _ v).pos
  have u : exp (h a) = 1 :=
    sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp r.symm).resolve_right p.ne'))
  have t := closedBall_subset_ball (x:=a) (by linarith only [d₀.pos] : R/4 < R)
  obtain b|⟨z,U,l⟩ := small_or_window (d₀.hol.mono t) (by linarith only [d₀.pos]) u
  · have y := ball_subset_ball (by linarith only [d₀.pos] : R/4/10^13 ≤ R) m
    rw [d₀.gap _ y,← mul_assoc]
    exact mul_lt_of_lt_one_left (sq_pos_of_pos (d₀.group _ y).pos) (b x m)
  exact (d₀.no_window l).elim

end Region

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
