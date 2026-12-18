module

public import MandelbrotArea.RescaleCircuitQuotient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# No earlier center can lie behind a frontier of deep returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public lemma divide (a : ℂ) (x : a ∈ S) (k : IsCompact S) (d : ∀ z ∈ S,
    DifferentiableAt ℂ f z) (u : ∀ z ∈ frontier S, 2*‖f z‖ ≤ 1) :
    f a ≠ 1 := by
  have h : DiffContOnCl ℂ f S := by
    refine ⟨fun z t ↦ (d z t).differentiableWithinAt,?_⟩
    rw [k.isClosed.closure_eq]
    exact fun z t ↦ (d z t).continuousAt.continuousWithinAt
  have l := Complex.norm_le_of_forall_mem_frontier_norm_le k.isBounded h
    (C:=1/2) (fun z t ↦ by linarith only [u z t]) (subset_closure x)
  intro e
  rw [e,norm_one] at l
  norm_num at l

/-- Strict separation is imposed on the frontier only. No information
about the critical orbit in the interior is needed. -/
public theorem exact_period (k : IsCompact S)
    (h : ∀ z ∈ frontier S, Contacts.Deep z n 2)
    (v : ∀ z ∈ frontier S, ∀ i < n, critical i z ≠ 0) :
    ∀ i < n, ∀ a ∈ S, critical i a ≠ 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro t a x e
    rcases Nat.eq_zero_or_pos ((n+1)%(i+1)) with o|o
    · obtain ⟨m,r⟩ := Nat.dvd_of_mod_eq_zero o
      have p : 0 < m := by
        by_contra! q
        rw [Nat.eq_zero_of_le_zero q,Nat.mul_zero] at r
        omega
      obtain ⟨g,b,d,l⟩ := quotient i m
      apply divide a x k (fun z _ ↦ b z) _ (l _ e p)
      intro z y
      have u : critical n z = critical i z * g z := by
        rw [← zero_start,r,d]
      have j := h z y i t
      rw [u,norm_mul] at j
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (v _ y i t))
      linarith only [j]
    obtain ⟨j,r⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
    have q : (n+1)%(i+1) < i+1 := Nat.mod_lt _ (Nat.succ_pos i)
    rw [r] at q
    have m : j < i := Nat.lt_of_succ_lt_succ q
    have p := ih j m (m.trans t)
    have d := remainder e (n+1)
    rw [r,zero_start,zero_start] at d
    apply divide (f:=fun z ↦ critical n z / critical j z) a x k
      (fun z y ↦ (critical_entire n z).div (critical_entire j z) (p z y)) _
      ((congrArg (fun u ↦ u/critical j a) d.symm).trans (div_self (p a x)))
    intro z y
    rw [norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (v _ y j (m.trans t))),one_mul]
    exact h _ y j (m.trans t)

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
