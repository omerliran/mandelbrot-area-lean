module

public import MandelbrotArea.RimReturnGapFence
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
# An arbitrarily large time ratio immediately before the first minimum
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

open Rescaling

public lemma span (a : m < I.card) (b : ∀ j ∈ I, i ≤ j)
    (u : ∀ j ∈ I, ∀ k ∈ I, j < k → j+p ≤ k) :
    ∃ j ∈ I, i + m*p ≤ j := by
  induction m generalizing I with
  | zero =>
    obtain ⟨j,t⟩ := Finset.card_pos.mp a
    exact ⟨j,t,by simpa using b j t⟩
  | succ m ih =>
    have r := Finset.card_pos.mp (Nat.zero_lt_of_lt a)
    let k := I.max' r
    have y : k ∈ I := I.max'_mem r
    have e : m < (I.erase k).card := by
      rw [Finset.card_erase_of_mem y]
      omega
    obtain ⟨j,t,w⟩ := ih e
      (fun _ g ↦ b _ (Finset.mem_of_mem_erase g))
      (fun _ f _ g ↦ u _ (Finset.mem_of_mem_erase f) _ (Finset.mem_of_mem_erase g))
    obtain ⟨v,h⟩ := Finset.mem_erase.mp t
    have l : j < k := lt_of_le_of_ne (I.le_max' j h) v
    refine ⟨k,y,?_⟩
    rw [Nat.succ_mul]
    have S := u _ h _ y l
    omega

public theorem time_ratio (s : c ∉ attracting) (a : 1 ≤ K)
    (Q : TwoMinima c n K i j l)
    (r : T*‖critical n c‖ ≤ ‖critical i c‖)
    (f : m < I.card)
    (u : ∀ h ∈ I, n/2 ≤ h ∧ h < n ∧ ‖critical h c‖ < T*‖critical n c‖) :
    n/2 + m * (Rescaling.gap i j + 1) < i := by
  obtain ⟨h,g,w⟩ := span (p:=Rescaling.gap i j+1) f (fun h y ↦ (u h y).1)
    (fun h b k t ↦ separated s a Q ((u h b).2.2.trans_le r) ((u k t).2.2.trans_le r))
  exact w.trans_lt (Q.restrict_time s a r (u h g).2.1 (u h g).2.2)

/-- The first minimum must be arbitrarily many transition lengths
beyond the midpoint, whenever a fixed gain occurs at a shielded index
with bounded derivative in the absence of coverage. -/
public theorem distant (s : c ∈ exceptional) (e : ¬Ample c)
    (w : 0 < A) (p : 0 < ε) (B : ℝ) (m : ℕ) (κ : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ κ ≤ K ∧ ∀ᶠ n in atTop,
    ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n → Shielded c n B →
      ∃ i j l, TwoMinima c n K i j l ∧
        n/2 + m*(Rescaling.gap i j + 1) < i := by
  obtain ⟨T,_,H⟩ := final_visits p m
  let K := max 1 (max κ (T^2*B))
  have a : 1 ≤ K := le_max_left _ _
  have b : κ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have t : T^2*B ≤ 10^126*K^2 := by
    have l : T^2*B ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [l,a,le_self_pow₀ a (by decide : (2:ℕ) ≠ 0)]
  refine ⟨K,a,b,?_⟩
  filter_upwards [H s.2 e w,two_minima s e w p a] with n h v
  intro q g Z
  obtain ⟨I,r,u⟩ := h q g
  obtain ⟨i,j,l,Q⟩ := v q g
  exact ⟨i,j,l,Q,time_ratio s.2 a Q (fence Z Q t).le r u⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
