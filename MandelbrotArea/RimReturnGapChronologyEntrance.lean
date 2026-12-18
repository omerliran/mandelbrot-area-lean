module

public import MandelbrotArea.RimReturnGapChronologyPassage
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
# A late return at the same scale is forced without a derivative lower bound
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
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma limit_cost {M : ℝ} (k : 1 ≤ K) (m : 1 ≤ M) (A : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧
      ∀ x y : ℝ, 0 < y → y ≤ M → T*x ≤ y*Gap.price →
        64*(x*Real.exp (expense A*A)) < y ∧ K*(x*Real.exp (expense A*A)) ≤ 1 := by
  let V := Real.exp (expense A*A)
  let T := 1+(64+K*M)*(Gap.price*V)
  have p : 0 < V := Real.exp_pos _
  have u := one_pos.trans_le k
  have w := one_pos.trans_le m
  have g := Gap.price_pos
  have v : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have z := one_pos.trans_le v
  refine ⟨T,v,?_⟩
  intro x y a b h
  have d : 64*(Gap.price*V) < T := by
    unfold T
    linarith only [show 0 < K*M*(Gap.price*V) by positivity]
  have e : K*M*(Gap.price*V) ≤ T := by
    unfold T
    linarith only [mul_pos g p]
  change 64*(x*V) < y ∧ K*(x*V) ≤ 1
  constructor
  · apply lt_of_mul_lt_mul_left _ z.le
    linarith only [mul_lt_mul_of_pos_right d a,mul_le_mul_of_nonneg_right h p.le]
  apply le_of_mul_le_mul_left _ z
  linarith only [e,mul_le_mul_of_nonneg_right h (mul_pos u p).le,
    mul_le_mul_of_nonneg_right b (show 0 ≤ K*Gap.price*V by positivity)]

public theorem entrance (b : 1 ≤ B) (k : 1 ≤ C) (d : 1 ≤ K) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j m : ℕ}, c ∉ attracting → Shielded c n B →
      2*(j+1) ≤ m → m ≤ n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      1 ≤ C*(‖critical n c‖*‖dyn c j‖) →
      (∀ i, n-m ≤ i → i < n → (1+T)*‖critical n c‖ ≤ ‖critical i c‖) →
        ∃ g, Strip c n 0 (‖critical n c‖+T*‖critical n c‖) g ∧
          K*(‖critical n c‖^2*FoldScale.weight c 0 g) ≤ 1 := by
  obtain ⟨A,a,U⟩ := initial_bound b k
  obtain ⟨M,u,Y⟩ := FoldScale.uniform b
  obtain ⟨T,t,V⟩ := limit_cost d u A
  have t₀ := one_pos.trans_le t
  refine ⟨T,t,?_⟩
  intro c n j m s h l e w q R
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have D : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  obtain ⟨g,Z,J⟩ := passage_cost s t₀ (Nat.sub_le n m) R
  have o : 0 < ‖critical n c‖+T*‖critical n c‖ := by positivity
  obtain ⟨F,B₀,M₀⟩ := U s h l e w q o
  rw [← Nat.sub_sub_self e] at B₀
  obtain ⟨x,y⟩ := V _ _ (mul_pos P D) (Y s h).2 J
  obtain ⟨f,E,X⟩ := late s b a o x h Z B₀ M₀ le_rfl
  exact ⟨f,E,(mul_le_mul_of_nonneg_left X (zero_le_one.trans d)).trans y⟩

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
