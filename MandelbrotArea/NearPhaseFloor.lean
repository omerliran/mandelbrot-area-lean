module

public import MandelbrotArea.ContactPhase
import Mathlib.Analysis.Complex.Polynomial.Basic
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A phase bound outside small multiplier disks, including the last period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages Carve.Clearance

public lemma no_return (u : Outside c n ε) (p : 0 < ε) (l : i < n) : critical i c ≠ 0 := by
  intro h
  obtain ⟨H,rfl,t⟩ := LocalSize.hit h
  exact u H ((Nat.le_of_dvd (Nat.succ_pos i) t).trans l) 0 (by simpa using p.le)
    (inverseBranch (central H)).center

public theorem shifted (s : Carve.Clearance.Scale c (n+1) R ρ ε)
    (u : Outside c (n+1) ε) (e : (quad c)^[n] x = 0) :
    128*R ≤ 2 * dist c x * ‖mulAt c x n‖ := by
  obtain ⟨z,t⟩ := IsAlgClosed.exists_pow_nat_eq (x-c) (by decide : 0 < (2:ℕ))
  have h : quad c z = x := by rw [quad,t,sub_add_cancel]
  have d : (quad c)^[n+1] z = 0 := by rw [iterate_succ_apply,h,e]
  have w := s.separate u d (y:=0) ⟨0,Nat.succ_pos n,rfl⟩
  have k : mulAt c z (n+1) = mulAt c x n * (2*z) := by
    rw [← h]
    exact (state c z (n+1)).2.unique ((state c (quad c z) n).2.comp z (quad_deriv c z))
  rw [k,norm_mul,norm_mul,Complex.norm_two,dist_zero_right] at w
  rw [dist_comm,dist_eq_norm,← t,norm_pow]
  linarith only [w]

public theorem Near.phase_floor (b : Near c x n B) (k : 1 ≤ B) (p : 0 < ε)
    (m : ε ≤ 1/2) (u : Outside c (n+1) ε) (e : (quad c)^[n] x = 0) :
    ε ≤ 10^121 * B * phaseValue c n x := by
  have v : 0 < dist c x := dist_pos.mpr fun r ↦ no_return u p (Nat.lt_succ_self n)
    ((critical_eq _ _).trans (by rwa [← r] at e))
  have y := one_pos.trans_le k
  let ρ := dist c x / (2*B)
  have a : 0 < ρ := by unfold ρ; positivity
  by_cases h : Hole c (n+1) ρ
  · let R := Real.sqrt (ε*ρ/10^120)
    have r : 0 < R := by unfold R; positivity
    have f : 10^120*R^2 = ε*ρ := by
      unfold R; rw [Real.sq_sqrt (by positivity)]; ring
    have s : Carve.Clearance.Scale c (n+1) R ρ ε := ⟨r,a,m,f.le,h⟩
    have d := pow_le_pow_left₀ (by positivity) (shifted s u e) 2
    have j : ρ*(2*B) = dist c x := div_mul_cancel₀ _ (by positivity)
    rw [phase_eq]
    apply le_of_mul_le_mul_right _ v
    have o := congrArg (· * (2*B)) f
    rw [mul_assoc ε,j] at o
    linarith only [o,mul_le_mul_of_nonneg_right d y.le,mul_nonneg (sq_nonneg R) y.le]
  unfold Hole at h
  push Not at h
  obtain ⟨z,⟨i,l,w⟩,t⟩ := h
  unfold ρ at t
  rw [lt_div_iff₀ (by positivity),dist_comm z] at t
  have j := mul_le_mul_of_nonneg_right k (dist_nonneg (x:=c) (y:=z))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|d
  · have o : x ≠ z := by rintro rfl; linarith only [j,t,v]
    have u' : Outside c i ε := fun H a ↦ u H (Nat.le_succ_of_le a)
    have a' : 0 < i := by
      by_contra! q
      rw [Nat.eq_zero_of_le_zero q] at e w
      exact o (e.trans w.symm)
    have g := b.between p m u' (fun _ l ↦ no_return u' p l) e ⟨0,0,a',rfl⟩ (.inr ⟨w,o⟩)
    rw [gauge_norm] at g
    rw [phase_eq]
    have z' : dist x z ≤ 10 * dist c x := by
      linarith only [t,j,dist_triangle_left x z c,v]
    linarith only [g,mul_le_mul_of_nonneg_right z'
      (mul_nonneg y.le (sq_nonneg ‖mulAt c x i‖))]
  have q := b z ⟨i,d,w⟩
  linarith only [q,j,t,dist_triangle_right c x z,v]

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
