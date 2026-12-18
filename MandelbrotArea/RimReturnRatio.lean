module

public import MandelbrotArea.RimReturnExpansion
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
# The derivative quotient at the previous visit for every fixed factor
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

/-- First entrance expansion using the last visit at scale B times
the endpoint. There is no lower limit on B beyond B > 1. -/
public theorem Missing.factor (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < B) (C : ℝ) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L m x}, 0 < L → L < δ →
      ‖(quad c)^[m] x‖ ≤ L → (∀ j < m, B*L ≤ ‖(quad c)^[j] x‖) →
      dist x c ≤ (C*L)^2 → K ≤ L * ‖mulAt c x m‖ := by
  let A := (B+1)/2
  let D := (A+1)/2
  have b : 1 < A := by unfold A;linarith only [t]
  have v : 1 < D := by unfold D;linarith only [b]
  have p := zero_lt_one.trans b
  have w := zero_lt_one.trans v
  have h : 1 < B/A := (one_lt_div p).mpr (by unfold A;linarith only [t])
  have u : 1/D < 1 := (div_lt_one w).mpr v
  have q : D/A < 1 := (div_lt_one p).mpr (by unfold D;linarith only [b])
  obtain ⟨δ,z,l⟩ := a.large s h u (by positivity) q (C/A) (show 0 < A*K by positivity)
  refine ⟨δ/A,by positivity,?_⟩
  intro L m x o f y g e
  have d : A*L < δ := by rw [mul_comm];exact (lt_div_iff₀ p).mp f
  have U : ‖(quad c)^[m] x‖ ≤ 1/D * (D/A * (A*L)) := y.trans_eq (by field_simp)
  have Z := l (by positivity) d U (fun j r ↦ by
    rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
    exact g _ r) (by rw [← mul_assoc,div_mul_cancel₀ _ p.ne'];exact e)
  rw [mul_assoc] at Z
  exact le_of_mul_le_mul_left Z p

public theorem Missing.ratio (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < B) (k₀ : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k q}, k < q → size c q < δ → size c k ≤ B*size c q →
      (∀ j, k < j → j < q → B*size c q ≤ size c j) →
      K ≤ ‖dyn c q‖ / ‖dyn c k‖ := by
  obtain ⟨δ,z,l⟩ := a.factor s t B (half_pos k₀)
  refine ⟨δ,z,?_⟩
  intro k q o f u h
  let m := q-(k+1)
  have e : q = m+k+1 := by unfold m;omega
  have j := size_pos s (by omega : 0 < q)
  have U : ‖(quad c)^[m] (quad c ((quad c)^[k] 0))‖ ≤ size c q := by
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply,show m+(k+1) = q by omega]
    exact le_rfl
  have Y := l j f U (fun i d ↦ by
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply]
    exact h (i+(k+1)) (by omega) (by omega)) (by
      rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) u 2)
  rw [Landing.ratio s e]
  linarith only [Y]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
