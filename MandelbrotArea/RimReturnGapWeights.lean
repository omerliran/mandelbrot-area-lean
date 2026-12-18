module

public import MandelbrotArea.RimReturnGapPartition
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
# Transport of square-root derivative weights along a return interval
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

@[expose] public def radius (c x : ℂ) (i : ℕ) := ‖(quad c)^[i] x‖

@[expose] public def arriving (c x : ℂ) (R : ℝ) (j : ℕ) :=
  if radius c x j < 2*R then Real.sqrt ‖mulAt c x j‖ else 0

@[expose] public def leaving (c x : ℂ) (R : ℝ) (i : ℕ) :=
  if radius c x i ≤ R then Real.sqrt ‖mulAt c x (i+1)‖ else 0

open Classical in
@[expose] public def localWeight (c x : ℂ) (R : ℝ) (i j : ℕ) : ℝ :=
  if interval (radius c x) R i (i+1+j) ∧ radius c x (i+1+j) < 2*R then
    Real.sqrt (R*‖mulAt c ((quad c)^[i+1] x) j‖)
  else 0

public lemma arriving_nn (c x : ℂ) (R : ℝ) (j : ℕ) : 0 ≤ arriving c x R j := by
  unfold arriving
  split <;> positivity

public lemma local_nn (c x : ℂ) (R : ℝ) (i j : ℕ) : 0 ≤ localWeight c x R i j := by
  unfold localWeight
  split <;> positivity

public lemma stage (c x : ℂ) (i j : ℕ) :
    radius c x (i+1+j) = ‖(quad c)^[j] ((quad c)^[i+1] x)‖ := by
  rw [radius,Nat.add_comm (i+1) j,iterate_add_apply]

public lemma local_eq (b : radius c x i ≤ R)
    (a : ‖(quad c)^[j] ((quad c)^[i+1] x)‖ < 2*R)
    (h : ∀ k < j, R < ‖(quad c)^[k] ((quad c)^[i+1] x)‖) :
    localWeight c x R i j = Real.sqrt (R*‖mulAt c ((quad c)^[i+1] x) j‖) := by
  have p : interval (radius c x) R i (i+1+j) := by
    refine ⟨b,by omega,?_⟩
    intro l u v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i+1 ≤ l)
    rw [stage]
    exact h _ (by omega)
  exact ite_eq_left ⟨p,(stage c x i j).trans_lt a⟩

public lemma local_mul (r : 0 < R) (c x : ℂ) (i j : ℕ) :
    Real.sqrt ‖mulAt c x (i+1)‖ * localWeight c x R i j =
      Real.sqrt R * part (radius c x) (arriving c x R) R i (i+1+j) := by
  unfold localWeight part arriving
  by_cases p : interval (radius c x) R i (i+1+j)
  · rw [ite_eq_left p]
    by_cases a : radius c x (i+1+j) < 2*R
    · rw [ite_eq_left a,ite_eq_left (And.intro p a),Nat.add_comm (i+1) j,
        NeutralCycle.weight_add c x j (i+1),norm_mul,Real.sqrt_mul r.le,Real.sqrt_mul (norm_nonneg _)]
      rw [point]
      ring
    rw [ite_eq_right a,ite_eq_right (fun h ↦ a h.2),mul_zero,mul_zero]
  rw [ite_eq_right p,ite_eq_right (fun h ↦ p h.1),mul_zero,mul_zero]

public lemma packet (r : 0 < R) (c x : ℂ) (i m : ℕ) :
    Real.sqrt ‖mulAt c x (i+1)‖ *
        (∑ j ∈ Finset.range (m+1), localWeight c x R i j) =
      Real.sqrt R * ∑ j ∈ Finset.Ico (i+1) (i+1+m+1),
        part (radius c x) (arriving c x R) R i j := by
  rw [Finset.sum_Ico_eq_sum_range,show i+1+m+1-(i+1)=m+1 by omega,
    Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ local_mul r c x i j)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
