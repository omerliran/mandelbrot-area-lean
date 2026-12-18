module

public import MandelbrotArea.RimReturnGapWeights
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
# Uniform weighted transfer across a band of first entries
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

public theorem row (s : InfiniteReturns c) (a : Missing c) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n x}, 0 < R → R < δ → ‖(quad c)^[n] x‖ ≤ R →
      ∀ i < n, K*leaving c x R i / Real.sqrt R ≤
        ∑ j ∈ Finset.Ico (i+1) (n+1), part (radius c x) (arriving c x R) R i j := by
  obtain ⟨δ,p,h⟩ := entered s a k
  refine ⟨δ,p,?_⟩
  intro R n x r t l i b
  by_cases q : radius c x i ≤ R
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i+1 ≤ n)
    have u : dist ((quad c)^[i+1] x) c ≤ R^2 := by
      rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) q 2
    have H : ‖(quad c)^[m] ((quad c)^[i+1] x)‖ ≤ R := by
      rw [← stage]
      exact l
    have J := h r t u H (local_nn c x R i)
      (fun _ _ b' h' ↦ (local_eq q b' h').ge)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr r),mul_comm _ (Real.sqrt R),← packet r,
      leaving,ite_eq_left q,mul_comm K]
    exact mul_le_mul_of_nonneg_left J (Real.sqrt_nonneg _)
  rw [leaving,ite_eq_right q,mul_zero,zero_div]
  exact Finset.sum_nonneg (fun j _ ↦ (part_bounds (arriving_nn c x R j)).1)

/-- The sum of the square roots of the derivatives just after
central visits is little-o of the scaled sum at visits to the
double disk. This holds simultaneously for all orbit segments
whose final point belongs to the closed central disk. -/
public theorem transfer (s : InfiniteReturns c) (a : Missing c) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n x}, 0 < R → R < δ → ‖(quad c)^[n] x‖ ≤ R →
      K * (∑ i ∈ Finset.range n, leaving c x R i) ≤
        Real.sqrt R * (∑ j ∈ Finset.range (n+1), arriving c x R j) := by
  obtain ⟨δ,p,h⟩ := row s a k
  refine ⟨δ,p,?_⟩
  intro R n x r t l
  have d := count (arriving_nn c x R) (h r t l)
  rw [← Finset.sum_div,← Finset.mul_sum,div_le_iff₀ (Real.sqrt_pos.mpr r),mul_comm _
    (Real.sqrt R)] at d
  exact d

public theorem failed_mass (s : InfiniteReturns c) (k : 0 < K)
    (h : ∀ δ : ℝ, 0 < δ → ∃ R n x, 0 < R ∧ R < δ ∧ ‖(quad c)^[n] x‖ ≤ R ∧
      Real.sqrt R * (∑ j ∈ Finset.range (n+1), arriving c x R j) <
        K * (∑ i ∈ Finset.range n, leaving c x R i)) :
    ¬Missing c := by
  intro a
  obtain ⟨δ,p,u⟩ := transfer s a k
  obtain ⟨R,n,x,r,t,l,j⟩ := h δ p
  exact j.not_ge (u r t l)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
