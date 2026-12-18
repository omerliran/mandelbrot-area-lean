module

public import MandelbrotArea.RimReturnGapSubperiodHalf
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# A large cumulative gain forces an arbitrarily short return of comparable size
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
namespace Subperiod
open Rescaling Rescaling.Span Rescaling.VisitsAtScale PhaseTube
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem powers (m : ℕ) (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ j : ℕ, 2^(m+1)*(j+1) ≤ n+1 ∧ ‖critical j c‖ ≤ C*‖critical n c‖ ∧
          ε ≤ ‖dyn c (j+1)‖ := by
  induction m generalizing k B with
  | zero => simpa only [Nat.zero_add,pow_one] using bisect u d v
  | succ m ih =>
    let L := 2^(m+1+1)
    have l : 0 < L := pow_pos (by decide) _
    obtain ⟨C,ε,b,p,F⟩ := bisect u d v
    have U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ b (n:=2)) u
    obtain ⟨A,η,a,q,G⟩ := ih U (Nat.mul_pos v l)
    refine ⟨A*C,min ε η,one_le_mul_of_one_le_of_one_le a b,lt_min p q,?_⟩
    intro c s f
    obtain ⟨N,H⟩ := eventually_atTop.1 (G s f)
    filter_upwards [F s f,eventually_ge_atTop (L*(N+1))] with n W M
    intro h g
    obtain ⟨j,o,r,e⟩ := W h g
    have J : j ≤ n := by omega
    by_cases x : L*(j+1) ≤ n+1
    · exact ⟨j,x,r.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans b) a) (norm_nonneg _)),
        (min_le_left _ _).trans e⟩
    have y : N+1 < j+1 := Nat.lt_of_mul_lt_mul_left (M.trans_lt (by omega : n < L*(j+1)))
    have z : k*(n+1)-1 ≤ k*L*(j+1)-1 := by
      rw [mul_assoc];exact Nat.sub_le_sub_right (Nat.mul_le_mul_left k (le_of_not_ge x)) _
    have t := (mul_le_mul_of_nonneg_left (proximity_mono c z)
      (show 0 ≤ 1+δ by positivity)).trans (g.trans (proximity_mono c (Nat.sub_le_sub_right J 1)))
    obtain ⟨i,V,R,E⟩ := H j (by omega) (inherited h J r) t
    refine ⟨i,?_,?_,(min_le_right _ _).trans E⟩
    · rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 2 V).trans o
    rw [mul_assoc];exact R.trans (mul_le_mul_of_nonneg_left r (zero_le_one.trans a))

public theorem short (m : ℕ) (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ j : ℕ, m*(j+1) ≤ n+1 ∧ j < n ∧ ‖critical j c‖ ≤ C*‖critical n c‖ ∧
          ε ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨C,ε,b,p,H⟩ := powers m u d v
  refine ⟨C,ε,b,p,?_⟩
  intro c s f
  filter_upwards [H s f] with n F
  intro h g
  obtain ⟨j,l,v,y⟩ := F h g
  have J := (Nat.mul_le_mul_right (j+1) (Nat.lt_two_pow_self (n:=m+1)).le).trans l
  have Z : 2*(j+1) ≤ n+1 :=
    (Nat.mul_le_mul_right _ (le_self_pow₀ (by decide : 1 ≤ (2:ℕ)) (Nat.succ_ne_zero m))).trans l
  exact ⟨j,(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans J,by omega,v,y⟩

end Subperiod
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
