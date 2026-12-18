module

public import MandelbrotArea.StringSelect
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A local square estimate independent of the length of the inverse orbit
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open Recurrence

public lemma Separated.far_apart (d : Separated I G) (l : i ∈ I) (m : j ∈ I)
    (e : i < j) (k : ¬contact G i j) :
    Disjoint (ball (G i 0) (scale G i/132)) (ball (G j 0) (scale G j/132)) := by
  apply Set.disjoint_left.mpr
  intro z v w
  rw [mem_ball] at v w
  unfold contact at k
  linarith only [d.gap l m e,k,v,w,dist_triangle_left (G i 0) (G j 0) z]

public lemma Separated.far_area (d : Separated I G)
    (a : 0 < A) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A)
    (r : ∀ i ∈ I, ∀ j ∈ I, i < j → ¬contact G i j) :
    ∑ i ∈ I, scale G i ^ 2 ≤ (136*A)^2 := by
  have t := radii_area (I:=I) (X:=fun i ↦ G i 0) (u:=fun i ↦ scale G i/132)
    (show 0 ≤ 136*A/132 by positivity)
    (fun _ _ ↦ by unfold scale; positivity)
    (fun i m ↦ by linarith [d.bound m,b i m])
    (fun i l j m v ↦ d.far_apart l m v (r i l j m v))
  simp only [div_pow,← Finset.sum_div] at t
  linarith

namespace StringOfDisks

variable (h : StringOfDisks c n G)
include h

/-- A uniform area bound on any disk about zero. The intermediate
images can overlap. The assumptions concern only the forward critical
values and the original univalent inverse. -/
public theorem area (q : clearance c n (scale G n)) (r : ∀ i ∈ I, i < n)
    (a : 0 < A) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A) :
    ∑ i ∈ I, scale G i ^ 2 ≤ 27744*A^2 := by
  obtain ⟨J,u,v,s⟩ := h.select q r
  have k := ((h.separated r).smaller u).far_area a (fun i m ↦ b _ (u m)) v
  linarith

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
