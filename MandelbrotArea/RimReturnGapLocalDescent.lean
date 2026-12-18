module

public import MandelbrotArea.RimReturnGapLocalScale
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
# Selecting local derivative records with an arbitrarily small return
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

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

/-- Descending to a local record does not require an increasing
factor for each step of the descent. -/
public theorem select (a : 2 ≤ A) (o : 0 ≤ K)
    (l : 0 < n) (b : ‖dyn c n‖ ≤ A) :
    ∃ i ∈ Ioc 0 n, ‖dyn c i‖ ≤ ‖dyn c n‖ ∧ Scaled c i A K ∧
      Real.exp (2*K*‖dyn c i‖)*dist (critical i c) c ≤
        Real.exp (2*K*‖dyn c n‖)*dist (critical n c) c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Scaled c n A K
    · exact ⟨n,⟨l,le_rfl⟩,le_rfl,h,le_rfl⟩
    unfold Scaled at h
    push Not at h
    obtain ⟨m,q,t,u⟩ := h
    have p : 0 < m := by
      by_contra! v
      rw [Nat.eq_zero_of_le_zero v,show ‖dyn c 0‖=1 by simp [dyn,orbit],mul_one] at u
      exact u.not_ge b
    have e : 2 * ‖dyn c m‖ ≤ ‖dyn c n‖ :=
      (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans u.le
    have k : ‖dyn c m‖ < ‖dyn c n‖ := by
      linarith only [u,a,mul_le_mul_of_nonneg_right a (norm_nonneg (dyn c m)),
        norm_nonneg (dyn c m)]
    have j := q.lt_of_ne (fun r ↦ k.ne (congrArg (fun j ↦ ‖dyn c j‖) r))
    obtain ⟨i,v,x,y,z⟩ := ih m j p (k.le.trans b)
    exact ⟨i,⟨v.1,v.2.trans q⟩,x.trans k.le,y,z.trans (scaled_drift o e t)⟩

public theorem recurring (a : 2 ≤ A) (o : 0 ≤ K)
    (t : ∃ n : ℕ, 0 < n ∧ ‖dyn c n‖ ≤ A ∧
      Real.exp (2*K*A)*dist (critical n c) c < ε) :
    ∃ i : ℕ, 0 < i ∧ ‖dyn c i‖ ≤ A ∧ Scaled c i A K ∧
      dist (critical i c) c < ε := by
  obtain ⟨n,w,b,g⟩ := t
  obtain ⟨i,v,r,j,y⟩ := select a o w b
  refine ⟨i,v.1,r.trans b,j,?_⟩
  exact ((le_mul_of_one_le_left dist_nonneg
    (Real.one_le_exp_iff.mpr (by positivity))).trans y).trans_lt
      ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left b (by positivity))) dist_nonneg).trans_lt g)

end Local

end Gap

namespace Gap.Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

/-- For every fixed radius factor there are arbitrarily late records
whose distance to zero is as small as desired. -/
public theorem samples :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ c : ℂ, InfiniteReturns c → ∀ K : ℝ, 0 ≤ K →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ‖critical k c‖ < ε ∧
        ‖dyn c (k+1)‖ ≤ A ∧ Scaled c (k+1) A K := by
  obtain ⟨_,η,_,_,_,h⟩ := guided_samples
  let A := max 2 (4*stretch (1-η)^2)
  have p : 2 ≤ A := le_max_left _ _
  refine ⟨A,p,?_⟩
  intro c s K o ε e
  rw [frequently_atTop]
  intro N
  obtain ⟨j,_,r⟩ := (Finset.range (N+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  let R := min ε ‖critical j c‖
  have t : 0 < R := lt_min e (norm_pos_iff.mpr (s.no_center j))
  let δ := Real.sqrt (R^2/Real.exp (2*K*A))
  have y : 0 < δ := by unfold δ;positivity
  obtain ⟨k,v,_,_,_,Y⟩ := (h c s δ y).exists
  have d : Real.exp (2*K*A) * dist (critical (k+1) c) c < R^2 := by
    rw [square_distance]
    have W := pow_lt_pow_left₀ v (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    unfold δ at W
    rw [Real.sq_sqrt (by positivity)] at W
    exact (lt_div_iff₀' (Real.exp_pos _)).mp W
  obtain ⟨i,l,b,F,U⟩ := recurring p o ⟨k+1,Nat.succ_pos _,Y.upper.trans
    (le_max_right _ _),d⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [square_distance] at U
  obtain ⟨Z,T⟩ := lt_min_iff.mp (lt_of_pow_lt_pow_left₀ 2 t.le U)
  exact ⟨i,le_of_not_gt (fun q ↦ T.not_ge (r i (Finset.mem_range.mpr (by omega)))),Z,b,F⟩

end Gap.Local

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
