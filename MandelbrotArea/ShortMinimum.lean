module

public import MandelbrotArea.PhaseBarrier
public import MandelbrotArea.TruncatedMinimum
public import MandelbrotArea.PullRegular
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
# A minimum principle across components of smaller period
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

open Carve.Clearance

public theorem first_hit (h : Pull a R n g) (m : x ∈ ball a R) (k : g x = x) :
    FirstHit x n := by
  refine ⟨zero h m k,fun i l ↦ ?_⟩
  rw [← Rigidity.meet k]
  exact h.simple_root l m

public lemma outside (q : FirstHit a n) (l : period H ≤ n) : a ∉ H.val := by
  obtain ⟨G,rfl,p⟩ := Sublevel.exact_center q
  exact fun b ↦ disjoint_left.mp (layer_disjoint (by omega : period H ≠ period G))
    (period_spec H b) (period_spec G (Dirichlet.center_in G))

variable {J : ℂ → ℝ}

public theorem short_minimum (p : 0 < R) (q : FirstHit a n)
    (u : AnalyticOnNhd ℂ F (ball a R)) (v : ContinuousOn J (ball a R))
    (d : ∀ z ∈ ball a R, F z ≠ 0)
    (bound : ∀ z ∈ ball a R, J z ≤ 10^6 → B * ‖F z‖ < 1 →
      J z ≤ 16 ∧ ¬ Outside z n (1/1024))
    (m : x ∈ closedBall a (R/4)) (j : J x ≤ 10^6) : 1 ≤ B * ‖F x‖ := by
  have y := mem_closedBall.mp m
  have i : x ∈ ball a R := mem_ball.mpr (by linarith)
  by_contra! t
  obtain ⟨_,l⟩ := bound x i j t
  unfold Outside at l
  push Not at l
  obtain ⟨H,f,w,k,e⟩ := l
  have b : MapsTo (Dirichlet.g H) (closedBall 0 (2*(1/1024))) (ball a R) := by
    have z := fits_component (outside q f) (by norm_num : (0:ℝ) ≤ 3)
      (by positivity : 0 < R/2) (by rw [dist_comm]; linarith : dist a x ≤ 3*(R/2))
      (by rw [low]; linarith : ‖w‖ ≤ low 3) e
    rw [show low 3 = 1/1024 by unfold low; norm_num] at z
    exact z.mono_right (ball_subset_ball' (by linarith))
  have s : closedBall (0:ℂ) (2*(1/1024)) ⊆ disk := closedBall_subset_ball (by norm_num)
  have h : AnalyticOnNhd ℂ (Dirichlet.g H) (closedBall 0 (2*(1/1024))) :=
    (show AnalyticOnNhd ℂ (Dirichlet.g H) disk from (inverseBranch (central H)).analytic).mono s
  have o : ∀ z ∈ closedBall (0:ℂ) (2*(1/1024)), (J ∘ Dirichlet.g H) z ≤ 10^6 →
      B * ‖(F ∘ Dirichlet.g H) z‖ < 1 → z ∈ ball 0 (2*(1/1024)) ∧
      (J ∘ Dirichlet.g H) z < 10^6 := by
    intro z zz l r
    obtain ⟨t,bad⟩ := bound _ (b zz) l r
    refine ⟨?_,lt_of_le_of_lt t (by norm_num)⟩
    rw [mem_ball_zero_iff]
    by_contra! bad'
    exact bad (outside_boundary H (s zz) (by linarith only [bad']) _)
  apply t.not_ge
  rw [← e]
  exact LevelLog.cutoff_minimum (f:=F ∘ Dirichlet.g H) (D:=J ∘ Dirichlet.g H)
    (fun z m ↦ (u _ (b m)).comp (h z m)) (v.comp h.continuousOn b)
    (fun _ m ↦ d _ (b m)) o (mem_closedBall_zero_iff.mpr (by linarith : ‖w‖ ≤ 2*(1/1024)))
    (by simpa only [comp_apply,e] using j)

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
