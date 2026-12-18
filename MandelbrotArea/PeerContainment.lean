module

public import MandelbrotArea.PeerWindow
public import MandelbrotArea.SublevelAlternative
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
A low derivative component meeting a sufficiently separated center stays inside its multiplier disk.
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

open Schottky Punctures

public theorem containment (p : 0 < L) (o : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ} {U : Set ℂ},
      clear (central H).val R (period H-1) → B ≤ R*jac H →
      IsPreconnected U → (central H).val ∈ U → (∀ y ∈ U, ‖dyn y (period H)‖ < L) →
      ∀ x ∈ U, dist x (central H).val * jac H ≤ ‖dyn x (period H)‖ + ε := by
  obtain ⟨B,v,t⟩ := Peers.linear o (add_pos p o)
  refine ⟨B,v,?_⟩
  intro H R U w m k a s x e
  have f : Continuous (fun y ↦ dist y (central H).val * jac H) :=
    (continuous_id.dist continuous_const).mul continuous_const
  have d (y) (h : dist y (central H).val * jac H ≤ L+ε) :
      dist y (central H).val * jac H ≤ ‖dyn y (period H)‖ + ε := by
    rw [← Shape.distance] at h ⊢
    have b := t w m _ h
    rw [norm_sub_rev] at b
    linarith only [b,norm_sub_norm_le (Shape.coord H y) (dyn y (period H))]
  apply d
  by_contra! r
  obtain ⟨y,g,j⟩ := k.intermediate_value a e f.continuousOn
    (show L+ε ∈ Icc (dist (central H).val (central H).val * jac H)
      (dist x (central H).val * jac H) from ⟨by simp; linarith,r.le⟩)
  linarith only [s y g,d _ j.le,j]

public theorem confined (p : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ} {c : ℂ},
      clear (central H).val R (period H-1) → B ≤ R*jac H →
      (central H).val ∈ piece c (period H) L →
      isolated c (period H-1) L ∧
      ∀ x ∈ piece c (period H) L, dist x (central H).val * jac H ≤ ‖dyn x (period H)‖ + 1 := by
  obtain ⟨B,v,h⟩ := containment p one_pos
  refine ⟨max B (Peers.buffer (L+1)),v.trans_le (le_max_left _ _),?_⟩
  intro H R c w k a
  obtain ⟨u,g⟩ := max_le_iff.mp k
  have y := h w u isPreconnected_connectedComponentIn a (fun _ t ↦ piece_lt t)
  have d := jac_pos H
  have e : 0 < L+1 := by linarith
  have j := (Peers.buffer_large e).trans_le g
  have t := pos_of_mul_pos_left (e.trans j) d.le
  have b (x) (m : x ∈ piece c (period H) L) : dist x (central H).val * jac H < L+1 :=
    (y x m).trans_lt (add_lt_add_left (piece_lt m) _)
  have q (x) (m : x ∈ piece c (period H) L) (z : critical (period H-1) x = 0) :=
    Peers.same_period e t w g (b _ m).le z
  refine ⟨?_,y⟩
  rw [isolated,Nat.sub_add_cancel (period_pos H)]
  exact ⟨fun x m ↦ w _ (mem_ball.mpr (lt_of_mul_lt_mul_right ((b x m).trans j) d.le)),
    fun _ r _ s ↦ (q _ r.1 r.2).trans (q _ s.1 s.2).symm⟩

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
