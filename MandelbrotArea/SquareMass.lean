module

public import MandelbrotArea.SquareInjection
public import MandelbrotArea.FactorBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two injective ways of summing over the auxiliary registers
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

variable {α β : Type}
@[expose] public def envelope [Fintype β] (e : β → ℤ) : ℝ := 1 / (size e:ℝ)^2

public lemma envelope_pos [Fintype β] (e : β → ℤ) : 0 < envelope e := by
  have h := size_pos e
  unfold envelope
  positivity

public theorem error_mass (β : Type) [Fintype β] : Summable (envelope (β:=β)) := by
  let g (x : ℤ) := 1 / ((x.natAbs:ℝ)+1)^2
  have a : Summable g := by
    have b : Summable (fun k : ℕ ↦ 1 / ((k:ℝ)+1)^2) := by
      simpa using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [g] using b
  refine (independent β (κ:=ℤ) (f:=fun _ ↦ g) (a:=fun _ ↦ ∑' n, g n)
    (fun _ ↦ a.hasSum)).summable.congr ?_
  intro x
  simp [envelope,size,g,Finset.prod_pow]

variable [Fintype α] {w : (α → ℕ) → ℝ}

@[expose] public def transport (w : (α → ℕ) → ℝ) (u : Input α) :=
  {v : Input α | Good v}.indicator (fun v ↦ w (X v) * envelope (err v)) u

public theorem raw_sum (h : Summable w) :
    Summable (fun u : Input α ↦ w (raw u) * envelope (err u)) :=
  (h.norm.mul_norm (error_mass (Aux α)).norm).of_norm.comp_injective raw_inj

public theorem transport_sum (h : Summable w) : Summable (transport w) := by
  unfold transport
  rw [← summable_subtype_iff_indicator]
  exact (h.norm.mul_norm (error_mass (Aux α)).norm).of_norm.comp_injective good_inj

public lemma transport_nn (p : ∀ x, 0 ≤ w x) (u : Input α) : 0 ≤ transport w u :=
  Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (p _) (envelope_pos _).le) _

end
end MandelbrotArea.Factors.Separated
