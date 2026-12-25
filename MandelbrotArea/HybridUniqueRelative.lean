module

public import MandelbrotArea.HybridUniqueDisk
public import MandelbrotArea.HybridUniqueRim
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Relative distortion near the common boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
namespace Bridge
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
public lemma mobius_avoids (v : w ∈ ann) (d : z ∈ ball (0:ℂ) R) (p : R < ‖w‖) :
    mobius w z ∈ ann := by
  have e := (mem_ball_zero_iff.mp d).trans p
  refine ⟨norm_pos_iff.mpr ?_,mem_ball_zero_iff.mp (mapsTo_mobius v.2 (mem_ball_zero_iff.mpr (e.trans v.2)))⟩
  intro h
  have i := mobius_mobius v.2 (e.trans v.2)
  rw [h,mobius_zero] at i
  exact e.ne (congrArg norm i.symm)

/-- Koebe on an exterior disk in the punctured coordinate. The constant
is uniform in the omitted point and in the position of the disk. -/
public lemma coordinate (h : b ∈ M) (v : w ∈ ann) (i : z ∈ ann)
    (t : x ∈ body b) (p : 0 < R) (u : R < ‖w‖) (l : r < 1)
    (m : ‖mobius w z‖ ≤ r*R) :
    dist (external b z) (external b w) ≤ 4/(1-r)^2 * dist (external b w) x := by
  let g := external b ∘ mobius w
  have s (y) (k : y ∈ ball (0:ℂ) R) := mobius_avoids v k u
  have n (y) (k : y ∈ ball (0:ℂ) R) : ‖y‖ < 1 :=
    (mem_ball_zero_iff.mp k).trans (u.trans v.2)
  have d : AnalyticOnNhd ℂ g (ball 0 R) :=
    fun y j ↦ (slice_analytic h _ (s _ j)).comp (mobius_analytic v.2 _ (mem_ball_zero_iff.mpr (n y j)))
  have j : InjOn g (ball 0 R) := by
    intro y a y' a' e
    have q := congrArg (Julia.coord b) e
    simp only [g,comp_apply,Backward.Tube.Slice.inverse h (s _ a),
      Backward.Tube.Slice.inverse h (s _ a')] at q
    exact (mobius_mobius v.2 (n _ a)).symm.trans
      ((congrArg (mobius w) q).trans (mobius_mobius v.2 (n _ a')))
  have A (y) (k : y ∈ ball (0:ℂ) R) : g y ≠ x :=
    fun e ↦ exterior h (s _ k) (e.symm ▸ t : g y ∈ body b)
  have f := omitted p d j A l (y:=mobius w z) (by rwa [dist_zero_right])
  simpa only [g,comp_apply,mobius_zero,mobius_mobius v.2 i.2] using f

@[expose] public def replace (a b : ℂ) (H : ℂ ≃ₜ ℂ) (z : ℂ) :=
  if z ∈ body a then H z else external b (Julia.coord a z)

public lemma displacement (h : a ∈ M) (l : b ∈ M) (k : ∀ z, ‖H z-z‖ ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ z, ‖replace a b H z-z‖ ≤ D := by
  obtain ⟨A,u,s⟩ := offset h
  obtain ⟨L,t,r⟩ := offset l
  have e : 0 ≤ B := (norm_nonneg _).trans (k 0)
  refine ⟨B+(L+A),by positivity,fun z ↦ ?_⟩
  by_cases i : z ∈ body a
  · rw [replace,ite_eq_left i]
    exact (k _).trans (le_add_of_nonneg_right (by positivity))
  rw [replace,ite_eq_right i]
  have v := s _ (parameter h i)
  rw [invert h i,norm_sub_rev] at v
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (r _ (parameter h i)) v)).trans (le_add_of_nonneg_left e)

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
