module

public import MandelbrotArea.RepeatTargets
public import MandelbrotArea.AreaDisks
public import MandelbrotArea.RegularDisk
public import MandelbrotArea.Residual
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact finite spacing tests

At a center of period q, for any multiple m q with m ≥ 2, take
the closest parameter satisfying either of the two orbit equations
and excluding returns at q. This minimum of a finite nonempty set
is comparable to the conformal radius, independently of q and m.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

public theorem finite (n k : ℕ) : {z | Target n k z}.Finite := by
  let N := (n+1)*(k+2)
  have l : n+1 < N := lt_mul_of_one_lt_right (Nat.succ_pos n) (by omega)
  apply ((collision_finite (by omega : N ≠ 0)).union
    (collision_finite (by omega : N ≠ n+1))).subset
  rintro z ⟨_,⟨h,_⟩|⟨h,_⟩⟩
  · left
    change critical N z = critical 0 z
    rw [← zero_start, iterate_succ_apply',show (quad z)^[N] 0 = 0 from h]
    simp [quad,critical]
  · right
    change critical N z = critical (n+1) z
    rw [← zero_start, iterate_succ_apply',show (quad z)^[N] 0 = -critical n z from h]
    simp [quad,critical]

variable (b : ↑centers)

public theorem outside (t : Target (index b) k c) : c ∉ (componentOf b).val := by
  intro m
  rcases t.2 with h|h
  · have u : (⟨c,h.2⟩ : ↑centers) = b := center_bijection.injective
      (Subtype.ext (connectedComponentIn_eq m).symm)
    exact t.1 ((congrArg (critical (index b)) (congrArg Subtype.val u)).trans (index_spec b).1)
  · exact h.2.2.2 (connectedComponentIn_subset attracting b.val m)

@[expose] public def radius (b : ↑centers) (k : ℕ) :=
  infDist b.val {z | Target (index b) k z}

public lemma closest (k : ℕ) :
    ∃ z, Target (index b) k z ∧ radius b k = dist z b.val := by
  obtain ⟨c,t,_⟩ := nearby (index_spec b).1 (index_spec b).2 k
  obtain ⟨z,m,e⟩ := (finite (index b) k).isCompact.exists_infDist_eq_dist ⟨c,t⟩ b.val
  exact ⟨z,m,e.trans (dist_comm _ _)⟩

public lemma radius_le (h : Target (index b) k c) : radius b k ≤ dist c b.val := by
  rw [dist_comm]
  exact infDist_le_dist_of_mem h

public theorem bounds (k : ℕ) :
    1/4 ≤ radius b k * unitScale b ∧ radius b k * unitScale b ≤ 25344 := by
  have p := scale_pos b
  have l : 1/4 ≤ radius b k * unitScale b := by
    obtain ⟨z,m,e⟩ := closest b k
    have u : 1/(4 * unitScale b) ≤ dist z b.val := le_of_not_gt
      fun g ↦ outside b m ((inverseBranch b).inner_disk (center_mem b) (mem_ball.mpr g))
    rw [e]
    linarith [(div_le_iff₀ (by positivity : 0 < 4 * unitScale b)).mp u]
  have v : 0 < radius b k := pos_of_mul_pos_left (by linarith : 0 < radius b k * unitScale b) p.le
  exact ⟨l,spacing (k:=k) (index_spec b).1 v
    (fun z g t ↦ (radius_le b t).not_gt (mem_ball.mp g))⟩

public lemma radius_pos (k : ℕ) : 0 < radius b k :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) (bounds b k).1) (scale_pos b).le

end
end MandelbrotArea.Periods.ReturnRatio
