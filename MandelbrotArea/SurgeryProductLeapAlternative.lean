module

public import MandelbrotArea.SurgeryProductLeapTransfer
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
# A long target produces a copy at an isolated record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductLeap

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
open ProductCopy

public theorem alternative (p : 0 < δ) (a : Span.scaleCost ≤ A) (w : 2 ≤ H)
    (t : 1 ≤ T) (b : 32 ≤ B) (d : 0 < D) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j, 2*(i+j)+1 < n ∧ Short c n i j A H C ∧
          (q*(j+1) ≤ n+1 ∨
            (i < j ∧ (∀ k ≤ i, T*‖critical j c‖ < ‖critical k c‖) ∧
              Replica c i j B ∧ Small c n i j A ∧ Burst c n j q B)) := by
  obtain ⟨K,k,F⟩ := record p b q u
  have h := one_pos.trans_le (Span.scale_one.trans a)
  have b' : 1 ≤ B := by linarith only [b]
  have y : A ≤ 16*A*K^2 := by
    linarith only [h,le_mul_of_one_le_right h.le (one_le_pow₀ (n:=2) k)]
  obtain ⟨C,m,G⟩ := ProductCopy.alternative p (a.trans y) w
    (one_le_mul_of_one_le_of_one_le t k)
    (one_le_mul_of_one_le_of_one_le b' (one_le_pow₀ (n:=2) k)) d q u
  refine ⟨C,m,?_⟩
  intro c s z
  filter_upwards [F s.2 z,G s z] with n V Y
  intro e g
  obtain ⟨i,j,v,I,l⟩ := Y e g
  rcases l with l|⟨_,P,R,_⟩
  · exact ⟨i,j,v,replace I le_rfl h
      (show ‖critical j c‖ ≤ 1*‖critical j c‖ by rw [one_mul]) (by simpa using y),Or.inl l⟩
  obtain ⟨m',l,r,t'⟩ := V g j (by omega)
  have Z := replace I l (show 0 < 16*A by positivity) r le_rfl
  refine ⟨i,m',by omega,replace Z le_rfl h
    (show ‖critical m' c‖ ≤ 1*‖critical m' c‖ by rw [one_mul])
    (by linarith only [h]),?_⟩
  rcases t' with a'|a'
  · exact Or.inl a'
  obtain ⟨x₁,x₂,x₃⟩ := transfer s.2 b' t r P R a'
  exact Or.inr ⟨x₁,x₂,x₃,a'.small s.2 h b' Z.witness x₃,a'⟩

end ProductLeap

end
end MandelbrotArea.Periods.Surgery
