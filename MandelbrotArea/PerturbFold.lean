module

public import MandelbrotArea.PerturbConjugate
public import MandelbrotArea.PhysicalGrowth
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Inverting a long return in the squared coordinate
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

@[expose] public def coreMap (F : ℂ × ℂ → ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :=
  (act F a)^[n] (F (a,z))

public lemma core_sq (F : ℂ × ℂ → ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :
    coreMap F a n (z^2) = (act F a)^[n+1] z :=
  (iterate_succ_apply _ _ _).symm

public lemma core_origin (F : ℂ × ℂ → ℂ) (a : ℂ) (n : ℕ) :
    coreMap F a n 0 = track F a (n+1) := by
  simpa only [zero_pow (by decide : 2 ≠ 0),track] using core_sq F a n 0

public lemma core_twice (F : ℂ × ℂ → ℂ) (a : ℂ) (n : ℕ) :
    coreMap F a n (track F a (n+1)^2) = track F a ((n+1)*2) := by
  rw [core_sq,mul_two,track,track,iterate_add_apply _ (n+1) (n+1)]

namespace Confined
variable (h : Confined F a 0)
include h

public lemma core_analytic (n : ℕ) : AnalyticAt ℂ (coreMap F a n) 0 := by
  have b := ((h.small.section_near (s:=a) (h.param.trans
    (by norm_num))).ana 0 (by norm_num))
  exact ((h.shift 1).slice n).comp_of_eq b (by simp [act])

public lemma pull_to (v : 0 < r) (p : ‖x‖ + r ≤ 8) (b : i ≤ k)
    (z : track F a k = x)
    (u : ∀ j : ℕ, 0 < j → j ≤ i → track F a j ∉ ball x r) :
    ∃ g, AnalyticOnNhd ℂ g (ball x r) ∧ g x = track F a (k-i) ∧
      ∀ w ∈ ball x r, ‖g w‖ ≤ 8 ∧ (act F a)^[i] (g w) = w := by
  induction i with
  | zero =>
    refine ⟨id,fun _ _ ↦ analyticAt_id,z.symm,fun w hw ↦ ⟨?_,rfl⟩⟩
    rw [id,← dist_zero_right]
    exact (dist_triangle w x 0).trans (by rw [dist_zero_right];linarith only [p,mem_ball.mp hw])
  | succ i ih =>
    obtain ⟨g,q,t,m⟩ := ih (by omega) (fun j l v ↦ u j l (by omega))
    have e (w) (hw : w ∈ ball x r) : g w ≠ value F a := by
      intro eq
      apply u (i+1) (by omega) le_rfl
      have j := (m w hw).2
      rw [eq] at j
      rw [track,iterate_succ_apply]
      exact j.symm ▸ hw
    have f : act F a (track F a (k-(i+1))) = g x := by
      rw [← next_track,show k-(i+1)+1 = k-i by omega,t]
    obtain ⟨y,an,d,l⟩ := h.small.inverse (f:=fun _ ↦ a) v q (fun _ _ ↦ analyticAt_const)
      (fun _ _ ↦ h.small_param) (fun w hw ↦ (m w hw).1) e (h.bound _) f
    refine ⟨y,an,d,fun w hw ↦ ⟨(l w hw).1.trans (by norm_num),?_⟩⟩
    rw [iterate_succ_apply,(l w hw).2]
    exact (m w hw).2

public theorem inverse_core (v : 0 < r) (p : ‖track F a (n+1)‖ + r ≤ 8)
    (u : ∀ j : ℕ, 0 < j → j ≤ n → track F a j ∉ ball (track F a (n+1)) r) :
    ∃ g, AnalyticOnNhd ℂ g (ball (track F a (n+1)) r) ∧
      g (track F a (n+1)) = 0 ∧
      ∀ w ∈ ball (track F a (n+1)) r, coreMap F a n (g w) = w := by
  let B := ball (track F a (n+1)) r
  obtain ⟨g,q,t,m⟩ := h.pull_to v p (Nat.le_succ n) rfl u
  let C : ℂ × ℂ → ℂ := fun w ↦ F (a,w.2)
  have b (w) (_ : w ∈ B) (z) (hz : ‖z‖ < 32) : AnalyticAt ℂ C (w,z) :=
    (h.small.ana _ (h.param.trans (by norm_num)) _ (by linarith)).comp_of_eq
      (analyticAt_const.prod analyticAt_snd) rfl
  have d (w) (_ : w ∈ B) : Near (fun z ↦ C (w,z)) a :=
    h.small.section_near (h.param.trans (by norm_num))
  obtain ⟨y,an,l⟩ := pull (f:=fun _ ↦ a) isOpen_ball b d q (fun w hw ↦
    (norm_sub_le _ _).trans (by linarith only [(m w hw).1,h.param]))
  refine ⟨y,an,?_,fun w hw ↦ ?_⟩
  · have a₀ := mem_ball_self (x:=track F a (n+1)) v
    apply (d _ a₀).inject (l _ a₀).1.le (by norm_num)
    rw [(l _ a₀).2.1,t,show n.succ-n = 1 by omega]
    simp [track,act,C]
  rw [coreMap,show F (a,y w) = g w from (l w hw).2.1]
  exact (m w hw).2

end Confined

end
end MandelbrotArea.Periods.Perturbation
