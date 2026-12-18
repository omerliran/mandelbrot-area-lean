module

public import MandelbrotArea.RimReturnGapMomentMatch
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# Signed contacts in the last part of the orbit at a parameter gain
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
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Angular (c : ℂ) (n m : ℕ) (R δ : ℝ) : Prop :=
  ∃ j : ℕ, m*(j+1) ≤ n+1 ∧ Point c n j ∧ dist (critical j c) (critical n c) < R ∧
    Fits c n j R δ

public theorem angle (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j m : ℕ} {R δ : ℝ},
      c ∉ attracting → Shielded c n B → j < n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      m*(j+1) ≤ n+1 → T*‖critical n c‖ < R → 0 < δ → δ ≤ 1 →
      16*squares c (n-(j+1)) n ≤ (δ^2 * ‖dyn c n‖ / R)^2 → Angular c n m R δ := by
  obtain ⟨T,t,U⟩ := located b a
  refine ⟨T,t,?_⟩
  intro c n j m R δ s h l d y e p q w
  obtain ⟨i,u,g,v,z⟩ := U s h l d e
  refine ⟨i,(Nat.mul_le_mul_left m (Nat.succ_le_succ u)).trans y,⟨R,g,v,z⟩,z.interior,
    fits s z p q (show n-(i+1)+1 = n-i by omega) ?_⟩
  linarith only [w,less c n (show n-(j+1) ≤ n-(i+1) by omega)]

public theorem window (b : 1 ≤ B) (p : 0 < ε) (j : 0 < m) (v : 0 < k) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ᶠ n in atTop,
      Shielded c n B → (1+ε)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
      ∀ R δ : ℝ, T*‖critical n c‖ < R → 0 < δ → δ ≤ 1 →
      16*squares c (n-((n+1)/m)) n ≤ (δ^2 * ‖dyn c n‖ / R)^2 →
      Angular c n m R δ := by
  obtain ⟨C,a,H⟩ := Subperiod.witness m b p v
  obtain ⟨T,t,U⟩ := angle b a
  refine ⟨T,t,?_⟩
  intro c s f
  filter_upwards [H s f] with n W
  intro h z R δ g e d w
  obtain ⟨i,l,o,x,_⟩ := W h z
  apply U s h o x l g e d
  have y : i+1 ≤ (n+1)/m := (Nat.le_div_iff_mul_le j).mpr ((Nat.mul_comm _ _).le.trans l)
  linarith only [w,less c n (show n-((n+1)/m) ≤ n-(i+1) by omega)]

public theorem coverage (s : c ∉ attracting) (b : 1 ≤ B) (p : 0 < ε) (u : 0 < m) (v : 0 < k)
    (h : ∀ T : ℝ, 1 ≤ T → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+ε)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
      ∃ R δ : ℝ, T*‖critical n c‖ < R ∧ 0 < δ ∧ δ ≤ 1 ∧
        16*squares c (n-((n+1)/m)) n ≤ (δ^2 * ‖dyn c n‖ / R)^2 ∧ ¬Angular c n m R δ) :
    Ample c := by
  by_contra f
  obtain ⟨T,t,F⟩ := window b p u v
  obtain ⟨_,⟨w,g,R,δ,x,y,d,z,l⟩,a⟩ := ((h T t).and_eventually (F s f)).exists
  exact l (a w g R δ x y d z)

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
