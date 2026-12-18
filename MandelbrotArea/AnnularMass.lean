module

public import MandelbrotArea.InverseMass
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
# A scale-local lower bound for univalent returns

Grouping by distance to zero gives a scale-independent lower bound
on the sum of inverse derivatives after the critical step. The
witnesses can be chosen arbitrarily late and arbitrarily close to
the critical point.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

public lemma cost_identity (s : InfiniteReturns c) (i : ℕ) :
    ‖(dyn c i)⁻¹‖ = 2 * ‖critical i c‖ * ‖(dyn c (i+1))⁻¹‖ := by
  have p := norm_pos_iff.mpr (s.no_center i)
  have w := norm_pos_iff.mpr (s.nonzero i)
  rw [norm_inv,norm_inv,dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  field_simp

public theorem annulus (s : InfiniteReturns c) (a : 0 < L) (t : 0 < r)
    (b : ∀ i ∈ I, Eligible c i ∧ ‖critical i c‖ ≤ r)
    (h : L*r < ∑ i ∈ I, ‖(dyn c i)⁻¹‖) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∃ J : Finset ℕ,
      (∀ i ∈ J, Eligible c i ∧ ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ) ∧
      L/4 < ∑ i ∈ J, ‖(dyn c (i+1))⁻¹‖ := by
  classical
  induction I using Finset.strongInductionOn generalizing r with
  | _ I ih =>
    have v : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      rw [Finset.sum_empty] at h
      exact (mul_pos a t).not_ge h.le)
    obtain ⟨m,w,u⟩ := I.exists_max_image (fun i ↦ ‖critical i c‖) v
    let ρ := ‖critical m c‖
    have p : 0 < ρ := norm_pos_iff.mpr (s.no_center m)
    have e : ρ ≤ r := (b m w).2
    let J := I.filter fun i ↦ ‖critical i c‖ ≤ ρ/2
    have j : J ⊂ I := ⟨Finset.filter_subset _ _,fun l ↦
      (half_lt_self p).not_ge (Finset.mem_filter.mp (l w)).2⟩
    by_cases l : L*(ρ/2) < ∑ i ∈ J, ‖(dyn c i)⁻¹‖
    · obtain ⟨R,d,k,A,m,o⟩ := ih J j (half_pos p)
        (fun i r ↦ ⟨(b _ (j.1 r)).1,(Finset.mem_filter.mp r).2⟩) l
      exact ⟨R,d,(k.trans (half_lt_self p).le).trans e,A,m,o⟩
    have k (i) (m : i ∈ I \ J) : Eligible c i ∧ ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ := by
      obtain ⟨d,o⟩ := Finset.mem_sdiff.mp m
      exact ⟨(b _ d).1,lt_of_not_ge fun v ↦ o (Finset.mem_filter.mpr ⟨d,v⟩),u i d⟩
    refine ⟨ρ,p,e,I \ J,k,?_⟩
    have q : (∑ i ∈ I \ J, ‖(dyn c i)⁻¹‖) ≤
        2*ρ * ∑ i ∈ I \ J, ‖(dyn c (i+1))⁻¹‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i z
      rw [cost_identity s i]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (k _ z).2.2 (by norm_num)) (norm_nonneg _)
    rw [Finset.sum_sdiff_eq_sub j.1] at q
    apply lt_of_mul_lt_mul_left _ p.le
    linarith [mul_le_mul_of_nonneg_left e a.le]

public theorem annular_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ ρ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ J : Finset ℕ,
        (∀ i ∈ J, Eligible c i ∧ ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ) ∧
        C < ∑ i ∈ J, ‖(dyn c (i+1))⁻¹‖ := by
  obtain ⟨L,a,t⟩ := inverse_mass
  refine ⟨L/4,by positivity,fun c s δ l ↦ ?_⟩
  obtain ⟨r,p,v,I,b,h⟩ := t c s δ l
  obtain ⟨ρ,w,e,J,d,j⟩ := annulus s a p b h
  exact ⟨_,w,e.trans v,J,d,j⟩

end
end MandelbrotArea.Periods.Renorm.Contraction
