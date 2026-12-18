module

public import MandelbrotArea.SurgeryDoubleWinding
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A precritical point appears in the required annulus at doubled depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


public structure Grid (c p : ℂ) (n : ℕ) (A : ℝ) (y w : ℂ) : Prop where
  first : y ∈ Punctures.zeros c n
  second : w ∈ Punctures.zeros c n
  nearest : ∀ z ∈ Punctures.zeros c n, dist y p ≤ dist z p
  positive : 0 < dist y p
  reach : ∀ z, ∀ j, (quad c)^[j] z = 0 → dist y p ≤ A^2*dist z p
  lower : dist y p ≤ Real.exp A * dist w y
  upper : dist w y ≤ Real.exp A * dist y p

public lemma Grid.sep (d : Grid c p n A y w) : w ≠ y :=
  dist_pos.mp (pos_of_mul_pos_right (d.positive.trans_le d.lower) (Real.exp_pos _).le)

public lemma pull (a : y ∈ Punctures.zeros c n) (b : x ∉ Punctures.zeros c (2*n)) :
    (quad c)^[n] x ≠ y := by
  obtain ⟨i,h,u⟩ := a
  intro e
  exact b ⟨i+n,by omega,by rw [iterate_add_apply,e,u]⟩

public theorem pair (s : Step A T α) (d : Grid c p n A y w)
    (v : (quad c)^[n] p = p) (l : 1-α ≤ ‖mulAt c p n‖) (u : ‖mulAt c p n‖ ≤ 1-α/2) :
    ∃ z ∈ ball (0:ℂ) (T/4), arc p y z ∈ Punctures.zeros c (2*n) := by
  by_contra! h
  let H := (quad c)^[n]
  let g := fun z ↦ (H (arc p y z)-y)/(w-y)
  have q := sub_ne_zero.mpr d.sep
  have a : AnalyticOnNhd ℂ g (ball 0 (T/4)) := by
    intro z _
    have j : AnalyticAt ℂ (arc p y) z :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id.cexp)
    exact (((iterate_entire c n _ (mem_univ _)).comp j).sub analyticAt_const).div
      analyticAt_const q
  have r (z) (t : z ∈ ball (0:ℂ) (T/4)) : g z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (pull d.first (h z t))) q
  have m (z) (t : z ∈ ball (0:ℂ) (T/4)) : g z ≠ 1 :=
    fun e ↦ pull d.second (h z t) (sub_left_inj.mp ((div_eq_one_iff_eq q).mp e))
  have e : g turn = g 0 := by unfold g; rw [arc_turn,arc_zero]
  have D : deriv g 0 = g 0 * mulAt c p n := by
    have k := ((((state c (arc p y 0) n).2.comp 0 (arc_deriv p y)).sub_const y).div_const (w-y))
    have j : deriv g 0 = ((orbit c (arc p y 0) n).2 * (p-y))/(w-y) := k.deriv
    unfold g H at *
    rw [j,arc_zero,v,mulAt]
    ring
  have b : |Real.log ‖g 0‖| ≤ A := by
    unfold g H
    rw [arc_zero,v,norm_div,← dist_eq_norm,← dist_eq_norm,dist_comm p y]
    have i := absolute_log d.positive (dist_pos.mpr d.sep) (Real.exp_pos A) d.lower d.upper
    rwa [Real.log_exp] at i
  obtain ⟨i,k⟩ := winding s a r m e D b
  exact k.not_ge (far_integer s.high l u i)

end Double

end
end MandelbrotArea.Periods.Surgery
