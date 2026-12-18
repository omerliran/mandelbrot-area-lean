module

public import MandelbrotArea.CriticalRadius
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
# Separation on both sides of a pair of critical values

One direction uses the full inverse disk. The other uses a subdisk
whose size depends on the ratio between the last value and the free
radius about it.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d₀ : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Rigidity.Moving
variable {I J : Finset ℕ} {v₀ t₀ a₀ : ℝ}

public structure Inner (c : ℂ) (n : ℕ) (R δ : ℝ) : Prop extends Isolated c n R where
  positive : 0 < δ
  short : 8*δ*(R+‖critical n c‖) ≤ R

public lemma Isolated.later (d : Isolated c n R) (l : i < j) (e : j ≤ n) :
    orbitRadius c n R j ≤ 4*dist (critical i c) (critical j c) := by
  obtain ⟨g,h⟩ := d.pull e
  by_contra! b
  rw [← h.origin d.nonzero e,← h.2] at b
  obtain ⟨w,m,t⟩ := koebe_quarter h.1.ana h.1.inj
    (show critical i c ∈ ball (g 0) (‖deriv g 0‖/4) by rw [mem_ball]; linarith)
  have a := h.1.solves w m
  rw [t,stage] at a
  have u := d.clear (i+(n-j)) (by omega)
  rw [a,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg d.pos.le] at u
  exact u.not_gt (mul_lt_of_lt_one_right d.pos (mem_ball_zero_iff.mp m))

namespace Inner
variable (d : Inner c n R δ)
include d

public lemma small : δ ≤ 1/8 := by
  apply le_of_mul_le_mul_left _ d.pos
  linarith only [d.short,mul_nonneg d.positive.le (norm_nonneg (critical n c))]

public lemma avoids (h : Pulls c n i R g) (l : i < n) :
    critical n c ∉ g '' ball 0 δ := by
  rintro ⟨w,m,e⟩
  rw [mem_ball_zero_iff] at m
  have a := Rigidity.Moving.size h.1.ana h.1.inj (m.le.trans d.small)
    (show ‖w‖ ≤ 5*‖w‖/4 by linarith [norm_nonneg w])
  rw [e,h.2,norm_sub_rev,← dist_eq_norm] at a
  have b := mul_lt_mul_of_pos_right m
    (norm_pos_iff.mpr (h.1.inj.deriv_ne_zero isOpen_ball Charts.center_mem
      (h.1.ana _ Charts.center_mem)))
  have v : dist (critical i c) (critical n c) < 8*δ*‖critical i c‖ := by
    linarith only [a,b,mul_le_mul_of_nonneg_left (h.quarter l) d.positive.le]
  have u : ‖critical i c‖ ≤ dist (critical i c) (critical n c) + ‖critical n c‖ := by
    rw [dist_eq_norm]
    linarith only [norm_sub_norm_le (critical i c) (critical n c)]
  linarith only [d.short,v,mul_le_mul_of_nonneg_left u d.positive.le,
    mul_nonneg (show 0 ≤ 1-8*δ by linarith [d.small]) (sub_nonneg.mpr (d.clear i l))]

public lemma earlier (l : i < j) (e : j ≤ n) :
    δ * orbitRadius c n R i ≤ 4 * dist (critical i c) (critical j c) := by
  obtain ⟨g,h⟩ := d.toIsolated.pull (l.le.trans e)
  have a : ball (0:ℂ) δ ⊆ disk := ball_subset_ball (by linarith [d.small])
  by_contra! b
  rw [← h.origin d.toIsolated.nonzero (l.le.trans e),← h.2,dist_comm] at b
  obtain ⟨w,m,t⟩ := koebe_quarter' (h.1.ana.mono a) (h.1.inj.mono a)
    (show critical j c ∈ ball (g 0) (δ * ‖deriv g 0‖/4) by rw [mem_ball]; linarith)
  apply d.avoids (h.through (by omega : i+(n-j) ≤ n)) (by omega)
  exact ⟨w,m,by rw [comp_apply,t,stage,Nat.add_sub_of_le e]⟩

end Inner

end
end MandelbrotArea.Periods.Renorm.Visits
