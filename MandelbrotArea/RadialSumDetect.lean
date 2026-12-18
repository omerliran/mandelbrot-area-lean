module

public import MandelbrotArea.RadialSumBarrier
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite tests for cells that can meet a neutral parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

variable {i j : ℕ × ℕ}

@[expose] public def suspect (p : ℕ) (a b : ℂ) (r : ℝ) :=
  ‖(orbit a b p).1 - b‖ ≤ error a b r r p + r ∧
  |‖(orbit a b p).2‖ - 1| ≤ error a b r r p

public lemma suspect_of (h : ‖c-a‖ ≤ r) (d : ‖z-b‖ ≤ r)
    (e : (orbit c z p).1 = z) (v : ‖(orbit c z p).2‖ = 1) :
    suspect p a b r := by
  obtain ⟨t,_,u⟩ := error_bound h d d p
  rw [e,norm_sub_rev] at t
  rw [secant_diag,norm_sub_rev] at u
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add t d),
    by rw [← v]; exact (abs_norm_sub_norm_le _ _).trans u⟩

public lemma suspect_limit (h : suspect p a b 0) : a ∈ Periods.level p 1 := by
  rw [suspect,error_zero,zero_add] at h
  exact ⟨b,sub_eq_zero.mp (norm_eq_zero.mp (h.1.antisymm (norm_nonneg _))),
    sub_eq_zero.mp (abs_eq_zero.mp (h.2.antisymm (abs_nonneg _)))⟩

public lemma closed_suspect (p : ℕ) :
    IsClosed {x : ℂ × ℝ | ∃ z ∈ closedBall (0:ℂ) 6, suspect p x.1 z x.2} := by
  apply closed_witness
  let X := (ℂ × ℝ) × ℂ
  have u : Continuous (fun x : X ↦ x.1.1) := continuous_fst.fst
  have v : Continuous (fun x : X ↦ x.1.2) := continuous_fst.snd
  have t := (continuous_orbit p).comp (u.prodMk continuous_snd)
  have e := continuous_error u continuous_snd v v p
  exact (isClosed_le (t.fst.sub continuous_snd).norm (e.add v)).inter
    (isClosed_le (t.snd.norm.sub continuous_const).abs e)

@[expose] public def radius (n : ℕ) := 2 * mesh n

public lemma radius_pos (n : ℕ) : 0 < radius n := mul_pos (by norm_num) (mesh_pos n)

public lemma radius_limit : Tendsto radius atTop (𝓝 0) := by
  unfold radius
  simpa using mesh_tendsto.const_mul 2

@[expose] public def clearOf (p n : ℕ) (i : ℕ × ℕ) :=
  ∀ j ∈ indices n, ¬suspect p (corner n i) (corner n j) (radius n)

public lemma clear_ball (h : 0 < p) (d : clearOf p n i) :
    ∀ c ∈ closedBall (corner n i) (radius n), c ∉ Periods.level p 1 := by
  intro c v y
  obtain ⟨z,t,u,w⟩ := neutral_mark h y
  obtain ⟨j,l,k⟩ := cover_cells t n
  exact d j l (suspect_of (by rwa [mem_closedBall,dist_eq_norm] at v) (cell_radius k) u w)

public lemma clear_label (h : 0 < p) (d : clearOf p n i) (e : c ∈ cell n i) :
    c ∈ layer p ↔ corner n i ∈ layer p := by
  have s := (convex_closedBall (corner n i) (radius n)).isPreconnected
  have y : c ∈ closedBall (corner n i) (radius n) := by
    rw [mem_closedBall,dist_eq_norm]
    exact cell_radius e
  have t := mem_closedBall_self (x:=corner n i) (radius_pos n).le
  exact ⟨uniform_layer h s (clear_ball h d) y t,uniform_layer h s (clear_ball h d) t y⟩

public lemma corner_mem (n : ℕ) (i : ℕ × ℕ) : corner n i ∈ cell n i := by
  have t (x : ℕ) : coord n x ∈ stripe n x :=
    ⟨le_rfl,lt_add_of_pos_right _ (mesh_pos _)⟩
  exact ⟨t _,t _⟩

public lemma corner_bound (h : j ∈ indices n) : corner n j ∈ closedBall (0:ℂ) 6 := by
  rw [mem_closedBall_zero_iff]
  have v := cell_in_square h (corner_mem n j)
  have t {x : ℝ} (u : x ∈ Ico (-3:ℝ) 3) : |x| ≤ 3 := abs_le.mpr ⟨u.1,u.2.le⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (t v.1) (t v.2)).trans (by norm_num))

public lemma eventually_clear {F : ℕ → ℕ × ℕ} (v : c ∉ Periods.level p 1)
    (e : ∀ n, c ∈ cell n (F n)) : ∀ᶠ n in atTop, clearOf p n (F n) := by
  let S := {x : ℂ × ℝ | ∃ z ∈ closedBall (0:ℂ) 6, suspect p x.1 z x.2}
  have g : (c,0) ∈ Sᶜ := by
    rintro ⟨z,_,u⟩
    exact v (suspect_limit u)
  have t := ((cell_centers e).prodMk_nhds radius_limit).eventually
    ((closed_suspect p).isOpen_compl.mem_nhds g)
  filter_upwards [t] with n y
  exact fun j h d ↦ y ⟨corner n j,corner_bound h,d⟩

end
end MandelbrotArea.Periods.RadialSum
