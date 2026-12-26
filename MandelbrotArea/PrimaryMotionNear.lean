module

public import MandelbrotArea.PrimaryMotionBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Short parameter segments avoiding a compact set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {F : ℂ ≃ₜ ℂ}
  {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ}

/-- Use the straight segment in the ambient parameter plane.
Its endpoints may belong to a set that is not locally path connected. -/
@[expose] public def travel (x y : ℂ) (t : I) : ℂ := x + (t.val : ℂ) * (y - x)

public lemma travel_start (x y : ℂ) : travel x y 0 = x := by simp [travel]
public lemma travel_end (x y : ℂ) : travel x y 1 = y := by simp [travel]

public lemma travel_cont (x y : ℂ) : Continuous (travel x y) := by
  unfold travel
  fun_prop

public lemma travel_near (a : D ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ t, travel x y t ∈ D := by
  obtain ⟨r,p,e⟩ := Metric.mem_nhds_iff.mp a
  filter_upwards [ball_mem_nhds x p] with y hy
  intro t
  apply e
  rw [mem_ball,dist_eq_norm,travel,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt
    (by simpa only [mem_ball,dist_eq_norm] using hy : ‖y-x‖ < r)

public lemma label_cont (i : ℕ) : Continuous (fun x : ℂ => (quad x)^[i] 0) := by
  induction i with
  | zero => exact continuous_const
  | succ i h =>
    simp_rw [iterate_succ_apply',quad]
    exact (h.pow 2).add continuous_id'

public lemma away_on_travel (e : IsClosed D)
    (g : ∀ i, 0 < i → i ≤ m → (quad x)^[i] 0 ∉ D) :
    ∀ᶠ y in 𝓝 x, ∀ i, 0 < i → i ≤ m → ∀ t, (quad (travel x y t))^[i] 0 ∉ D := by
  have v : ∀ᶠ y in 𝓝 x, ∀ i ∈ Ioc 0 m, ∀ t, (quad (travel x y t))^[i] 0 ∉ D := by
    apply (eventually_all_finite (finite_Ioc 0 m)).mpr
    intro i q
    exact travel_near ((label_cont i).continuousAt.preimage_mem_nhds
      (e.isOpen_compl.mem_nhds (g i q.1 q.2)))
  exact v.mono fun y k i p q => k i ⟨p,q⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
