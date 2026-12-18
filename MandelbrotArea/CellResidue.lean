module

public import MandelbrotArea.RectRemainder
public import MandelbrotArea.KernelPole
public import Mathlib.Analysis.Complex.RemovableSingularity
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cauchy's residue formula on one cell
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

public theorem rect_quotient (h : a < c) (j : c < b) (u : DifferentiableOn ℂ f (box a b))
    (v : DifferentiableOn ℂ g (box a b)) (q : g c = 0) (p : deriv g c ≠ 0)
    (r : ∀ z ∈ box a b, z ≠ (c:ℂ) → g z ≠ 0) :
    rect (fun z ↦ f z / g z) a b = f c / deriv g c * (2*π*I) := by
  let L := dslope g (c:ℂ)
  let H := f / L
  have m := box_mem h j
  have d : DifferentiableOn ℂ L (box a b) := (Complex.differentiableOn_dslope m).mpr v
  have t : DifferentiableOn ℂ H (box a b) := by
    apply u.div d
    intro z l
    by_cases e : z = (c:ℂ)
    · rw [e,show L = dslope g (c:ℂ) from rfl,dslope_same]; exact p
    unfold L
    rw [dslope_of_ne _ e,slope_def_field,q,sub_zero]
    exact div_ne_zero (r _ l e) (sub_ne_zero.mpr e)
  have e : H c = f c / deriv g c := by unfold H L; rw [Pi.div_apply,dslope_same]
  rw [← e]
  apply remove_regular h j ((Complex.differentiableOn_dslope m).mpr t)
  intro z hz ne
  have n := sub_ne_zero.mpr ne
  have o := r z hz ne
  rw [dslope_of_ne _ ne,slope_def_field,simple,show H z = f z / (g z / (z-c)) by
    unfold H L; rw [Pi.div_apply,dslope_of_ne _ ne,slope_def_field,q,sub_zero]]
  field_simp
  ring

public lemma mem_cell : z ∈ box (cut k n) (cut k (n+1)) ↔ Cell k n z :=
  ⟨fun m ↦ ⟨m.1.1,m.1.2,m.2⟩,fun m ↦ ⟨⟨m.left,m.right⟩,m.height⟩⟩

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

public theorem rect_kernel (n : ℕ) :
    rect d.kernel (cut d.scale.k n) (cut d.scale.k (n+1)) =
      ↑(Real.exp (F n)) * (2*π*I) := by
  let k := d.scale.k
  have h : cut k n < pole k n := by linarith [(pole_gaps k n).1]
  have j : pole k n < cut k (n+1) := by linarith [(pole_gaps k n).2]
  rw [← d.pole_value n]
  exact rect_quotient h j (fun _ m ↦ (d.numerator_diff (mem_cell.mp m)).differentiableWithinAt)
    (fun _ m ↦ (dwave (mem_cell.mp m).pos k).differentiableAt.differentiableWithinAt)
    (wave_pole k n) (by rw [wave_deriv]; exact speed_ne n) (fun _ m ↦ (mem_cell.mp m).no_zero)

end Extension

end
end MandelbrotArea.AnalyticSum
