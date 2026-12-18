module

public import MandelbrotArea.CriticalSeparation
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Disjoint disks and a square bound along the forward critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n i j k l q : ℕ} {R r B δ L C A t : ℝ}
  {I J : Finset ℕ}

open Expansion Julia Envelope Recurrence Rigidity.Moving

@[expose] public def share (c : ℂ) (n : ℕ) (R δ : ℝ) (i : ℕ) :=
  δ * orbitRadius c n R i / 5

namespace Inner
variable (d : Inner c n R δ)
include d

public lemma nonneg (i : ℕ) : 0 ≤ share c n R δ i := by
  have := d.positive
  have := d.pos
  unfold share orbitRadius
  positivity

public lemma thin (l : i < n) : 10 * share c n R δ i ≤ ‖critical i c‖ := by
  obtain ⟨g,h⟩ := d.toIsolated.pull l.le
  rw [share,← h.origin d.toIsolated.nonzero l.le]
  linarith only [mul_le_mul_of_nonneg_right d.small (norm_nonneg (deriv g 0)),h.quarter l]

public lemma separate (l : i < j) (b : j ≤ n) :
    10/9 * share c n R δ i + 10/9 * share c n R δ j ≤
      dist (critical i c) (critical j c) := by
  unfold share
  linarith only [d.earlier l b,mul_le_mul_of_nonneg_left (d.toIsolated.later l b) d.positive.le,
    mul_le_mul_of_nonneg_right d.small (dist_nonneg (x:=critical i c) (y:=critical j c))]

public theorem total (u : ∀ i ∈ I, i < n) (a : 0 ≤ A)
    (b : ∀ i ∈ I, ‖critical i c‖ ≤ A) :
    ∑ i ∈ I, share c n R δ i ^ 2 ≤ A^2 := by
  have g := radii_area (I:=I) (X:=fun i ↦ critical i c) (u:=fun i ↦ 10/9 * share c n R δ i)
    (show 0 ≤ 10/9*A by positivity)
    (fun i _ ↦ mul_nonneg (by norm_num) (d.nonneg i))
    (fun i m ↦ by linarith [d.thin (u i m),b i m]) (by
      intro i _ j m l
      apply Set.disjoint_left.mpr
      intro z x y
      rw [mem_ball] at x y
      linarith only [x,y,d.separate l (u j m).le,dist_triangle_left (critical i c) (critical j c) z])
  simp only [mul_pow,← Finset.mul_sum] at g
  linarith

public lemma radial (u : ∀ i ∈ I, i < n) :
    RadialBound I (fun i ↦ ‖critical i c‖ ^ 2) (fun i ↦ share c n R δ i^2) := by
  refine ⟨fun _ _ ↦ sq_nonneg _,fun j _ J v h ↦
    d.total (fun _ m ↦ u _ (v m)) (norm_nonneg _) ?_⟩
  exact fun i m ↦ le_of_sq_le_sq (h i m) (norm_nonneg _)

end Inner

end
end MandelbrotArea.Periods.Renorm.Visits
