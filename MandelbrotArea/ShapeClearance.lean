module

public import MandelbrotArea.ShapeFloor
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
Uniform clearance on the inner part of an isolated window

Compare the logarithms from a candidate parameter back to the
center. The resulting contradiction uses the earlier return gap
only at the center.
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public lemma positive (v : Window H R) : 0 < R := by
  have q := v.mem
  rw [mem_ball,dist_self] at q
  linarith

public lemma large_back (v : Window H R) (k : 1 ≤ K)
    (u : ∀ z ∈ ball (central H).val R, 1 ≤ K*‖F z‖)
    (a : AnalyticOnNhd ℂ F (ball (central H).val R))
    (p : 0 < T) (b : dist x (central H).val ≤ R/4) (j : ‖F x‖ ≤ T) :
    ‖F (central H)‖ ≤ Real.exp (2*Real.log (2+K*T)*1) * T := by
  have o := positive v
  have d : dist (central H).val x ≤ R/4 := by rwa [dist_comm]
  have s : ball x (R/2) ⊆ ball (central H).val R := ball_subset_ball' (by linarith)
  have P := one_pos.trans_le k
  have w := compare_at_scale (B:=K) (L:=1) (A:=2+K*T) (half_pos o) P
    (by linarith only [mul_pos P p]) (a.mono s) (fun _ m ↦ u _ (s m))
    (by linarith only [mul_le_mul_of_nonneg_left j P.le])
    (mem_ball.mpr (by linarith : dist (central H).val x < R/2)) (by linarith)
  exact w.trans (mul_le_mul_of_nonneg_left j (Real.exp_pos _).le)

public theorem clearance (p : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R → B ≤ R*jac H →
      ∀ x, dist x (central H).val ≤ R/4 → ∀ i < period H-1,
        T < ‖critical i x‖ * ‖dyn x (period H-1)‖ := by
  obtain ⟨K,k,u⟩ := earlier
  let y := Real.exp (2*Real.log (2+K*T)*1) * T
  refine ⟨gapCost y,gapCost_pos _,?_⟩
  intro H R d m x b i l
  by_contra! h
  have j : ‖critical i (central H) * dyn (central H) (period H-1)‖ ≤ y :=
    large_back d k (fun _ v ↦ u d _ v i l)
      (fun z _ ↦ ((critical_entire i).analyticAt z).mul (dyn_analytic z _)) p b
      (by rwa [norm_mul])
  rw [norm_mul] at j
  have e := (center_gap H (show 0 < 8*R by linarith [positive d]) d.free l).trans
    (gapCost_mono (by positivity) j)
  linarith only [gapCost_pos y,m,e]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
