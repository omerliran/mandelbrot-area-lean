module

public import MandelbrotArea.ShortCover
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Analytic continuation of a short cycle across a longer component

Choose a marking at any interior point. Lifting the parameter map
then follows this marking on the whole multiplier disk.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Topology

variable {a : ↑centers} {m q : ℕ} {x : ℂ × ℂ} {t : ℂ}

public lemma lift_short (p : 0 < m) (l : m < index a+1)
    (s : t ∈ ball (0:ℂ) 1) (h : system m x = (0,(inverseBranch a).g t)) :
    ∃ Z : ℂ → ℂ × ℂ, AnalyticOnNhd ℂ Z (ball 0 1) ∧ Z t = x ∧
      ∀ u ∈ ball (0:ℂ) 1, system m (Z u) = (0,(inverseBranch a).g u) := by
  classical
  let B := inverseBranch a
  let D := ball (0:ℂ) 1
  let o : D := ⟨t,s⟩
  let _ : ContractibleSpace D := (convex_ball (0:ℂ) 1).contractibleSpace ⟨o.val,o.property⟩
  let _ : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  have b : Continuous (fun z : D ↦ B.g z) :=
    continuousOn_iff_continuous_domRestrict.mp B.analytic.continuousOn
  let f : C(D,ℂ × ℂ) := ⟨fun z ↦ (0,B.g z),continuous_const.prodMk b⟩
  have v : system m x ∈ {0} ×ˢ layer (index a+1) := by
    rw [h]
    exact ⟨rfl,layer_graph a s⟩
  let e : large := ⟨x,interior_subset (eligible p l v).1⟩
  obtain ⟨g,⟨g0,lift⟩,_⟩ := (cover p l).existsUnique_continuousMap_lifts f
    (a₀:=o) (e₀:=e) h (fun z ↦ ⟨rfl,layer_graph a z.property⟩)
  let Z : ℂ → ℂ × ℂ := fun u ↦ if y : u ∈ D then (g ⟨u,y⟩).val else x
  have val (u) (y : u ∈ D) : Z u = (g ⟨u,y⟩).val := by simp [Z,y]
  have cont : ContinuousOn Z D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr (fun u ↦ (val u u.property).symm)
  have eq (u) (y : u ∈ D) : system m (Z u) = (0,B.g u) := by
    rw [val _ y]
    exact congrFun lift ⟨u,y⟩
  refine ⟨Z,?_,(val t s).trans (congrArg Subtype.val g0),eq⟩
  intro u hu
  have d := (eligible p l (show system m (Z u) ∈ {0} ×ˢ layer (index a+1) by
    rw [eq u hu]; exact ⟨rfl,layer_graph _ hu⟩)).2
  obtain ⟨I,ia,_,left,_⟩ := invert (an_system m (Z u)) (eq u hu)
    (fun y e ↦ d.1 (e.trans (map_zero _).symm))
  have la : AnalyticAt ℂ (fun w ↦ ((0:ℂ),B.g w)) u := analyticAt_const.prod (B.analytic _ hu)
  apply (ia.comp_of_eq la rfl).congr
  filter_upwards [isOpen_ball.eventually_mem hu,
    (cont.continuousAt (isOpen_ball.mem_nhds hu)).eventually left] with y hy k
  rw [eq _ hy] at k
  exact k

end NeutralCycle

end
end MandelbrotArea.Periods
