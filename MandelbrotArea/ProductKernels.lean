module

public import MandelbrotArea.OddDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Products of independent absolutely convergent kernels
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open OddKernel

public theorem mult {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun u : ι × κ ↦ f u.1 * g u.2) (a*b) :=
  h.mul k (h.summable.norm.mul_norm k.summable.norm).of_norm

set_option maxHeartbeats 900000 in
public theorem independent (ι : Type) [Fintype ι] {κ : Type} {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun k : ι → κ ↦ ∏ i, f i (k i)) (∏ i, a i) := by
  revert f a
  refine Fintype.induction_empty_option (P := fun α [Fintype α] ↦
    ∀ {f : α → κ → ℝ} {a : α → ℝ}, (∀ i, HasSum (f i) (a i)) →
      HasSum (fun k : α → κ ↦ ∏ i, f i (k i)) (∏ i, a i)) ?_ ?_ ?_ ι
  · intro α β _ e ih f a t
    let := Fintype.ofEquiv β e.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl κ)).hasSum_iff,
      ← Fintype.prod_equiv e (fun i ↦ a (e i)) a (fun _ ↦ rfl)]
    refine (ih (f:=fun i ↦ f (e i)) (a:=fun i ↦ a (e i)) (fun i ↦ t (e i))).congr_fun fun x ↦ ?_
    rw [comp_apply]
    symm
    apply Fintype.prod_equiv e
    intro i
    simp
  · intro f a _
    simp
  · intro α _ ih f a t
    let b : (Option α → κ) ≃ κ × (α → κ) := Equiv.piOptionEquivProd
    rw [← b.symm.hasSum_iff,Fintype.prod_option]
    refine (mult (t none) (ih (f:=fun i ↦ f (some i)) (a:=fun i ↦ a (some i)) (fun i ↦ t (some i)))).congr_fun fun x ↦ ?_
    rw [comp_apply,Fintype.prod_option]
    rfl

variable {ι κ : Type} [Fintype ι]
public theorem repeat_sum {f : κ → ℝ} {a : ℝ} (h : HasSum f a) (n : ℕ) :
    HasSum (fun k : Fin n → κ ↦ ∏ i, f (k i)) (a^n) := by
  simpa using independent (Fin n) (f:=fun _ ↦ f) (a:=fun _ ↦ a) (fun _ ↦ h)

public theorem absolute {f : ι → κ → ℝ} (s : ∀ i, Summable (f i)) :
    HasSum (fun k : ι → κ ↦ ‖∏ i, f i (k i)‖) (∏ i, (∑' n, ‖f i n‖)) := by
  simp_rw [norm_prod]
  exact independent ι (f:=fun i n ↦ ‖f i n‖) (a:=fun i ↦ ∑' n, ‖f i n‖) (fun i ↦ (s i).norm.hasSum)

end
end MandelbrotArea.Factors
