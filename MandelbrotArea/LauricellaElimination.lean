module

public import MandelbrotArea.LauricellaSummation
public import MandelbrotArea.GeometricArea
public import MandelbrotArea.Neutral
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
# The inverse multiplier and its reflection are algebraic over the multiplier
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

public lemma from_orbit {q : ℕ} (hq : 0 < q) (x : ℂ) (m t : Base x)
    (hm : ‖(m:ℂ)‖ = 1) (ht : ‖(t:ℂ)‖ = 1)
    (p : (orbit z y q).1 = y) (h : (t:ℂ) = m.val * (orbit z y q).2) :
    IsAlgebraic (Base x) z := by
  let T := innerRes (X : Polynomial (Base x)) (Polynomial.C m) (Polynomial.C t) q
  have a (w : ℂ) : aeval w T = 0 ↔ ∃ u, (orbit w u q).1 = u ∧
      (t:ℂ) = m.val * (orbit w u q).2 := by
    have e (P : Polynomial (Base x)) : (aeval w).toRingHom P = aeval w P := rfl
    simpa only [T,e,aeval_X,aeval_C] using!
      inner_iff (aeval w).toRingHom X (Polynomial.C m) (Polynomial.C t) hq
  refine ⟨T,?_,(a z).mpr ⟨y,p,h⟩⟩
  intro e
  obtain ⟨u,g,k⟩ := (a 0).mp (by rw [e,map_zero])
  have v := congrArg norm k
  rw [norm_mul,hm,one_mul,ht] at v
  exact origin_excluded hq zero_lt_one le_rfl (pair_of_level ⟨u,g,v.symm⟩)

public lemma both (p : Collar U r) (e : x ∈ unit) :
    IsAlgebraic (Base x) (Arc.extended U x) ∧
    IsAlgebraic (Base x) (reflect (Arc.extended U) x) := by
  have v : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp e
  have a : x ∈ closedBall (0:ℂ) (1+r) :=
    mem_closedBall_zero_iff.mpr (v.le.trans (le_add_of_nonneg_right p.pos.le))
  obtain ⟨y,h⟩ := p.equation x a
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at h
  let t : Base x := ⟨x,X,aeval_X _⟩
  have d : x*conj x = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,v];norm_num
  have u : conj x⁻¹ = x := by rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_left d).symm
  constructor
  · exact from_orbit (Nat.succ_pos _) x 1 t (by simp) v h.1 (by
      change x = 1 * _
      rw [one_mul,h.2])
  · rw [reflect,u]
    apply from_orbit (q:=period U-1+1) (y:=conj y) (Nat.succ_pos _) x t 1 v (by simp)
    · rw [(orbit_conj _ _ _).1,h.1]
    · rw [(orbit_conj _ _ _).2,h.2]
      exact d.symm

end
end MandelbrotArea.Lauricella
