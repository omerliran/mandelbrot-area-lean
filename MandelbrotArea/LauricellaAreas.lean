module

public import MandelbrotArea.LauricellaElimination
public import MandelbrotArea.GeometricPeriod
public import MandelbrotArea.Factorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Each component, each period and each positive-index moment has a finite special-function expression
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Periods Metric MeasureTheory Polynomial
variable {U : ↑components} {r : ℝ}

public lemma energy_sum (U : ↑components) :
    HasSum (energy (Arc.extended U)) (volume.real U.val) := by
  have l : (inverseBranch (central U)).g =ᶠ[𝓝 0] Arc.extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (Arc.restrict U hz).symm)
  apply (Collar.area_sum U).congr_fun
  intro n
  rw [energy,taylor,centerTerm,coefficient,l.iteratedDeriv_eq n]

public lemma bounded (p : Collar U r) (n : ℕ) : ‖taylor (Arc.extended U) n‖ ≤ 6 := by
  have l : (inverseBranch (central U)).g =ᶠ[𝓝 0] Arc.extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (Arc.restrict U hz).symm)
  rw [taylor,← l.iteratedDeriv_eq n]
  exact (p.coefficients n).trans (div_le_self (by norm_num)
    (one_le_pow₀ (le_add_of_nonneg_right p.pos.le)))

public theorem component (U : ↑components) : (volume.real U.val:ℂ) ∈ constants := by
  obtain ⟨r,p⟩ := Collar.exists_width U
  have hr := lt_add_of_pos_right (1:ℝ) p.pos
  have d := p.analytic.mono (show unit ⊆ closedBall (0:ℂ) (1+r)
    from sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.le))
  obtain ⟨s,u,v,g⟩ := regular_integral d (integrand_analytic d)
    (fun _ h ↦ (both p h).1) (fun _ h ↦ (both p h).2) hr
  rw [integral_energy u (p.analytic.mono (closedBall_subset_closedBall v.le))
    (bounded p) (energy_sum U)] at g
  have a : (2:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have b := of_alg (K.inv_mem (K.mul_mem (show (2:ℂ) ∈ K by norm_num) I_mem))
  simpa only [inv_mul_cancel_left₀ a] using constants.mul_mem b g

public theorem period_area (q : ℕ) : (area q:ℂ) ∈ constants := by
  rw [Collar.area_block,Complex.ofReal_sum]
  exact constants.sum_mem fun U _ ↦ component U

public theorem positive_moment {n : ℕ} (p : 0 < n) : moment n ∈ constants := by
  rw [moment_finite p,Complex.ofReal_sum]
  apply constants.mul_mem (by norm_num)
  apply constants.sum_mem
  intro q h
  unfold signedArea
  split
  · split
    · exact period_area q
    · rw [Complex.ofReal_neg]
      exact constants.neg_mem (period_area q)
  · simp

end
end MandelbrotArea.Lauricella
