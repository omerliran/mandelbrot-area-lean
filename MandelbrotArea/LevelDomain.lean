module

public import MandelbrotArea.LevelContacts
public import MandelbrotArea.PreimageMidpoint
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# Two logarithmic contacts can be joined with bounded real part
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)
open Periods.Renorm

public lemma domain {V U : Set ℂ} (op : IsOpen U) (o : IsOpen V)
    (k : IsPreconnected V) (u : AnalyticOnNhd ℂ h U) (y : InjOn h U)
    (m : V ⊆ h '' U) : IsOpen (U ∩ h ⁻¹' V) ∧ IsPreconnected (U ∩ h ⁻¹' V) := by
  have c : AnalyticOnNhd ℂ (invFunOn h U) V := by
    intro x t
    obtain ⟨z,b,rfl⟩ := m t
    exact inverse_analytic op y b (u _ b)
  have q : U ∩ h ⁻¹' V = invFunOn h U '' V := by
    ext z
    constructor
    · intro t
      exact ⟨h z,t.2,y.leftInvOn_invFunOn t.1⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨(invFunOn_pos (m hx)).1,show h _ ∈ V by rw [(invFunOn_pos (m hx)).2]; exact hx⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun _ t ↦ inter_mem (op.mem_nhds t.1)
    ((u _ t.1).continuousAt.preimage_mem_nhds (o.mem_nhds t.2)),?_⟩
  rw [q]
  exact k.image _ c.continuousOn

public theorem Peak.domain (m : Peak h a R z d M) (l : 163840 ≤ M) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ U ⊆ closedBall a R ∧
      (∀ x ∈ U, (h x).re < 1) ∧ ∃ v ∈ U, ∃ w ∈ U, exp (h v) = 1 ∧ exp (h w) = 1 ∧ v ≠ w := by
  let D := ball z (80/‖deriv h z‖)
  let V := ball (h z) 20 ∩ {x : ℂ | x.re < 1}
  have o : IsOpen V := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have f : Convex ℝ V := (convex_ball _ _).inter
    (convex_halfSpace_lt Complex.reCLM.isLinear 1)
  have t : D ⊆ ball z (d/2048) := ball_subset_ball (m.room l)
  have u : D ⊆ closedBall a R := t.trans (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith only [m.ge])).trans m.sub))
  have e : 0 < M := by linarith only [l]
  have i := Schottky.injective (m.regular.mono u) (m.slope e) (fun _ v ↦ m.variation e (t v))
  obtain ⟨p,b⟩ := LevelLog.domain isOpen_ball o f.isPreconnected (m.regular.mono u) i
    (inter_subset_left.trans (m.screen l))
  refine ⟨_,p,b,inter_subset_left.trans u,fun _ v ↦ v.2.2,?_⟩
  obtain ⟨x,y,s,t,g,j,w⟩ := pair m.at_level.2
  obtain ⟨v,q,rfl⟩ := m.screen l s
  obtain ⟨r,k,rfl⟩ := m.screen l t
  exact ⟨v,⟨q,s,(real_zero g).trans_lt zero_lt_one⟩,r,⟨k,t,(real_zero j).trans_lt zero_lt_one⟩,
    g,j,fun e ↦ w (congrArg h e)⟩

end
end MandelbrotArea.LevelLog
