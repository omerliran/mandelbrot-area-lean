module

public import MandelbrotArea.RimReturnGapFold
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform comparable precritical landings at every infinitely renormalizable parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

/-- A finite certificate at every positive derivative record. -/
public theorem at_record (s : NoShort c n) (h : Low c A n) (i : 0 < n)
    (p : 1 ≤ A) (t : 0 < η) (u : η < 1)
    (a : 16384*η*A ≤ 1) (b : 8192*A*(64*η*A) ≤ 1) :
    ∃ k < n, ∃ L : ℝ, 0 < L ∧
      Backward.Inverse c (critical n c) c n (‖dyn c n‖*L^2) ∧
      Nearby c k L (9*(1/η^3)+16) (16*(1024*A/η)) (9*stretch (1-η)) := by
  let R := 4*‖c‖*‖dyn c n‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical n c) c n R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope i
    linarith only [Z]
  obtain ⟨m,l,D,f,g,v,_,Q,w,q,e,Y,z⟩ := obstruction s p₀ F
  obtain ⟨L,r,J,M⟩ := fold s h p t u a b l rfl Y z Q w q e
  refine ⟨n-m-1,by omega,L,r,?_,M⟩
  have W : ‖dyn c n‖*L^2 ≤ D*‖v‖ :=
    (mul_le_mul_of_nonneg_left J (norm_nonneg _)).trans_eq (chart_size Y z)
  rcases W.eq_or_lt with d|d
  · rw [d]; exact ⟨_,Y,z⟩
  have B := Y.pos
  have U := norm_pos_iff.mpr s.nonzero
  have O : Backward.Inverse c (critical n c) c n (D*‖v‖) := ⟨_,Y,z⟩
  have E := O.shrink (div_pos (mul_pos U (sq_pos_of_pos r)) B) ((div_lt_one B).mpr d)
  rwa [mul_div_cancel₀ _ B.ne'] at E

public theorem landings :
    ∃ C D T : ℝ, 0 < C ∧ 0 < D ∧ 1 ≤ T ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ k L, 0 < L ∧ L < δ ∧ Nearby c k L C D T := by
  obtain ⟨A,p,H⟩ := Visits.frequent_low
  obtain ⟨η,t,u,a,b⟩ := fraction p
  have Z := one_pos.trans_le p
  have V : 1 ≤ 9*stretch (1-η) := by
    have J := stretch_mono le_rfl (sub_nonneg.mpr u.le)
      (show 1-η<1 by linarith only [t])
    rw [stretch_zero] at J
    linarith only [J]
  refine ⟨9*(1/η^3)+16,16*(1024*A/η),9*stretch (1-η),by positivity,by positivity,V,?_⟩
  intro c s δ r
  obtain ⟨n,h,y,d⟩ := ((H c s).and_eventually
    ((eventually_gt_atTop 0).and (diminishing s (sq_pos_of_pos r)))).exists
  obtain ⟨k,_,L,o,E,F⟩ := at_record (no_short s n) h y p t u a b
  refine ⟨k,L,o,?_,F⟩
  apply lt_of_pow_lt_pow_left₀ 2 r.le
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (dyn c n))
  exact (d E).trans_eq (mul_comm _ _)

public theorem Nearby.slow (p : 0 < L) (q : 0 < C) (t : 1 ≤ T) (h : Nearby c k L C D T) :
    ∃ z, ‖z‖ ≤ (1+C)*L ∧ Slow c z (k+1) (2*(1+C)*D) ((1+C)*T) := by
  obtain ⟨x,e,d,l,y⟩ := h
  obtain ⟨z,rfl⟩ := MandelbrotArea.Periods.Ramified.root c x
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at d
  have Z : ‖z‖ ≤ (1+C)*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact d.trans (mul_le_mul_of_nonneg_right
      (by linarith only [q,sq_nonneg C]) (sq_nonneg _))
  refine ⟨z,Z,by rw [iterate_succ_apply];exact e,?_,?_⟩
  · rintro (_|i) j
    · rw [iterate_zero_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
        (by linarith only [q]) t)
    rw [iterate_succ_apply,mul_assoc]
    exact Z.trans (mul_le_mul_of_nonneg_left (y i (by omega)) (by positivity))
  have K : ‖mulAt c z (k+1)‖ = ‖mulAt c (quad c z) k‖ * (2*‖z‖) := by
    rw [NeutralCycle.weight_add,norm_mul]
    have j : ‖mulAt c z 1‖ = 2*‖z‖ := by simp [mulAt,orbit]
    rw [j];rfl
  rw [K]
  linarith only [mul_le_mul_of_nonneg_right Z (norm_nonneg (mulAt c (quad c z) k)),
    mul_le_mul_of_nonneg_left l (show 0 ≤ 1+C by positivity)]

/-- Uniform constants are independent of the complex parameter. -/
public theorem uniform :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ c : ℂ, InfiniteReturns c → Repeats c A B := by
  obtain ⟨C,D,T,p,q,t,h⟩ := landings
  refine ⟨2*(1+C)*D,(1+C)*T,by positivity,
    one_le_mul_of_one_le_of_one_le (by linarith only [p]) t,?_⟩
  intro c s δ r
  obtain ⟨k,L,v,w,J⟩ := h c s (δ/(1+C)) (by positivity)
  obtain ⟨z,b,U⟩ := J.slow v p t
  refine ⟨k+1,Nat.succ_pos _,z,b.trans_lt ?_,U⟩
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp w

public theorem not_missing (s : InfiniteReturns c) : ¬ Missing c := by
  obtain ⟨A,B,p,q,h⟩ := uniform
  exact fun t ↦ t ⟨A,B,p,q,h c s⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
