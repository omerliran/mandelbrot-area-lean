module

public import MandelbrotArea.SurgeryOptimalProductAlternative
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Shortening by halving or encountering a large derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductCopy

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct

public theorem half (p : 0 < δ) (b : 1 ≤ B) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n, n+1 < q*(j+1) →
        ‖dyn c (j+1)‖ ≤ B →
        ∃ r, 2*(r+1) ≤ j+1 ∧ ‖critical r c‖ ≤ C*‖critical j c‖ := by
  obtain ⟨L,l,F⟩ := Span.Powers.multiples u b p
  obtain ⟨C,_,t,_,H⟩ := Gap.Subperiod.half b l
  refine ⟨C,t,?_⟩
  intro c s f
  obtain ⟨N,Y⟩ := eventually_atTop.mp (F s f)
  filter_upwards [eventually_ge_atTop (q*(N+1))] with n w
  intro g j k e d
  have y : N+1 < j+1 := Nat.lt_of_mul_lt_mul_left (w.trans_lt (by omega : n < q*(j+1)))
  have z : n ≤ q*(j+1)-1 := by omega
  have h : (1+δ)*proximity c n ≤ proximity c (n-1) := by
    rw [add_comm]
    exact (le_div_iff₀ (proximity_pos s n)).mp (le_sub_iff_add_le.mp g)
  have J := (mul_le_mul_of_nonneg_left (proximity_mono c z)
    (show 0 ≤ 1+δ by positivity)).trans (h.trans (proximity_mono c (Nat.sub_le_sub_right k 1)))
  obtain ⟨r,v,x,_⟩ := H s d (fun t ↦ (Y j (by omega) t d).not_ge J)
  exact ⟨r,v,x⟩

public theorem scan (p : 0 < δ) (b : 1 ≤ B) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n,
        ∃ r ≤ j, ‖critical r c‖ ≤ C*‖critical j c‖ ∧
          (q*(r+1) ≤ n+1 ∨ B < ‖dyn c (r+1)‖) := by
  obtain ⟨C,t,H⟩ := half p b q u
  refine ⟨C^q,one_le_pow₀ t,?_⟩
  intro c s f
  filter_upwards [H s f] with n V
  intro g
  have G (m : ℕ) : ∀ j ≤ n, ∃ r ≤ j, ‖critical r c‖ ≤ C^m*‖critical j c‖ ∧
      (q*(r+1) ≤ n+1 ∨ B < ‖dyn c (r+1)‖ ∨ 2^m*(r+1) ≤ j+1) := by
    induction m with
    | zero =>
      intro j l
      exact ⟨j,le_rfl,by simp,Or.inr (Or.inr (by simp))⟩
    | succ m ih =>
      intro j l
      have E := le_mul_of_one_le_left (norm_nonneg (critical j c)) (one_le_pow₀ t (n:=m+1))
      by_cases w : q*(j+1) ≤ n+1 ∨ B < ‖dyn c (j+1)‖
      · exact ⟨j,le_rfl,E,w.imp_right Or.inl⟩
      push Not at w
      obtain ⟨i,x,y⟩ := V g j l w.1 w.2
      obtain ⟨r,h,k,z⟩ := ih i (by omega)
      refine ⟨r,by omega,?_,?_⟩
      · rw [pow_succ,mul_assoc]
        exact k.trans (mul_le_mul_of_nonneg_left y (pow_nonneg (zero_le_one.trans t) _))
      refine z.imp_right (Or.imp_right ?_)
      intro a
      rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 2 a).trans x
  intro j k
  obtain ⟨r,h,x,a⟩ := G q j k
  refine ⟨r,h,x,?_⟩
  rcases a with z|z|z
  · exact Or.inl z
  · exact Or.inr z
  exact Or.inl (((Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=q)).le).trans z).trans
    (Nat.succ_le_succ k))

end ProductCopy

end
end MandelbrotArea.Periods.Surgery
