module

public import MandelbrotArea.ShapeCapture
public import MandelbrotArea.Neutral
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
Reverse transfer away from the neutral parameters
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

@[expose] public def mismatch (a : ℂ) (k : ℕ) (z : ℂ) :=
  max ‖(orbit a z k).1-z‖ (‖(orbit a z k).2‖-1)

public lemma mismatch_pos (p : 0 < k) (v : a ∉ test k) (e : a ∉ neutral) (z : ℂ) :
    0 < mismatch a k z := by
  by_contra! t
  obtain ⟨l,r⟩ := max_le_iff.mp t
  have b := sub_eq_zero.mp (norm_eq_zero.mp (l.antisymm (norm_nonneg _)))
  have y : ‖(orbit a z k).2‖ ≤ 1 := by linarith only [r]
  rcases y.eq_or_lt with f|f
  · apply e
    refine mem_iUnion.mpr ⟨k-1,?_⟩
    rw [Nat.sub_add_cancel p]
    exact ⟨z,b,f⟩
  exact v ⟨z,b,f⟩

public lemma mismatch_bound (m : Blocks H k 5 ε) (u : x ∈ boundedReturns H)
    (t : x ∈ test (period H*k)) (o : 0 < ε) :
    ∃ y ∈ closedBall (0:ℂ) 4, mismatch (project H x) k y ≤ 2*ε := by
  have d := u.1.trans (by norm_num : (4:ℝ) ≤ 5)
  have q := m.regular x d
  obtain ⟨z,f,v,w⟩ := captured u t
  let y := phase H x z
  have e : scaledMap H x k y = y := by unfold y; rw [iterate_phase q,v]
  have b : ‖deriv (scaledMap H x k) y‖ < 1 := by
    rw [iterate_deriv H q,show y/scale H x = z from mul_div_cancel_left₀ _ q]
    exact w
  refine ⟨y,mem_closedBall_zero_iff.mpr f,max_le ?_ ?_⟩
  · have a := m.accuracy d (show ‖y‖ ≤ 5 from f.trans (by norm_num)) le_rfl
    rw [e,norm_sub_rev] at a
    rw [(state _ _ _).1]
    exact a.trans (by linarith)
  have j := m.derivative d (y:=y) f
  rw [norm_sub_rev,mulAt] at j
  linarith only [j,b,norm_sub_norm_le (orbit (project H x) y k).2 (deriv (scaledMap H x k) y)]

public theorem reverse (p : 0 < k) (v : a ∉ test k) (e : a ∉ neutral) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → a ∉ slice H k := by
  have h : Continuous (mismatch a k) := by
    have t := (continuous_orbit k).comp (show Continuous (fun z : ℂ ↦ (a,z)) from
      continuous_const.prodMk continuous_id)
    exact ((t.fst.sub continuous_id).norm).max (t.snd.norm.sub continuous_const)
  obtain ⟨z,_,u⟩ := (isCompact_closedBall (0:ℂ) 4).exists_isMinOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ h.continuousOn
  have r := mismatch_pos p v e z
  have l : 0 < mismatch a k z/4 := by positivity
  obtain ⟨B,g,m⟩ := blocks (by norm_num : (0:ℝ)<5) k l
  refine ⟨B,g,?_⟩
  intro H R W C w
  obtain ⟨y,f,b⟩ := mismatch_bound (m W C) (x:=lift H a) w.1 (mem_layer.mp w.2).1 l
  rw [project_lift] at b
  have d : mismatch a k z ≤ mismatch a k y := u f
  linarith only [r,d,b]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
