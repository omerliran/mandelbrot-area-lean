module

public import MandelbrotArea.RimReturnGapChronologyReturn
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
# An unconditional renewal inequality over the last twice-short-return interval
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

public lemma sum_limit {M : ℝ} (k : 1 ≤ K) (m : 1 ≤ M) (A : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧
      ∀ x y : ℝ, 0 < y → y ≤ M → T*x ≤ y*33 →
        64*(x*Real.exp (expense A*A)) < y ∧ K*(x*Real.exp (expense A*A)) ≤ 1 := by
  let V := Real.exp (expense A*A)
  let T := 1+(64+K*M)*(33*V)
  have p : 0 < V := Real.exp_pos _
  have u := one_pos.trans_le k
  have w := one_pos.trans_le m
  have g : 0 < (33:ℝ) := by norm_num
  have v : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have z := one_pos.trans_le v
  refine ⟨T,v,?_⟩
  intro x y a b h
  have d : 64*(33*V) < T := by
    unfold T
    linarith only [show 0 < K*M*(33*V) by positivity]
  have e : K*M*(33*V) ≤ T := by
    unfold T
    linarith only [mul_pos g p]
  change 64*(x*V) < y ∧ K*(x*V) ≤ 1
  constructor
  · apply lt_of_mul_lt_mul_left _ z.le
    linarith only [mul_lt_mul_of_pos_right d a,mul_le_mul_of_nonneg_right h p.le]
  apply le_of_mul_le_mul_left _ z
  linarith only [e,mul_le_mul_of_nonneg_right h (mul_pos u p).le,
    mul_le_mul_of_nonneg_right b (show 0 ≤ K*33*V by positivity)]


public theorem local_sum (b : 1 ≤ B) (k : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B →
      2*(j+1) ≤ n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      1 ≤ C*(‖critical n c‖*‖dyn c j‖) →
        ∃ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I ∧
          (∀ i ∈ I, n-2*(j+1) ≤ i) ∧
          ‖dyn c n‖ < T * ∑ i ∈ I, ‖critical n c‖*FoldScale.rate c i := by
  let K := 1+4*scaleCost*C^2
  have d : 1 ≤ K := by
    have y := one_pos.trans_le scale_one
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨A,a,U⟩ := initial_bound b k
  obtain ⟨M,u,Y⟩ := FoldScale.uniform b
  obtain ⟨T,t,V⟩ := sum_limit d u A
  have t₀ := one_pos.trans_le t
  refine ⟨T,t,?_⟩
  intro c n j s h l w q
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have E : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  obtain ⟨g,D,I,J,X,L⟩ := short_prefix s (sq_pos_of_pos P) (mul_pos t₀ P) l
  refine ⟨I,by rwa [add_mul,one_mul],X,?_⟩
  by_contra! z
  have Z := mul_le_mul_of_nonneg_left z P.le
  rw [mul_left_comm,Finset.mul_sum] at Z
  simp only [← mul_assoc (‖critical n c‖),← sq] at Z
  rw [FoldScale.initial s t₀] at L
  have W := mul_le_mul_of_nonneg_left L t₀.le
  rw [mul_add T,mul_div_cancel₀ _ t₀.ne'] at W
  have e : T*(‖critical n c‖^2*FoldScale.weight c (n-2*(j+1)) g) ≤
      ‖critical n c‖*‖dyn c n‖*33 := by linarith only [W,Z]
  obtain ⟨x,y⟩ := V _ _ (mul_pos P E) (Y s h).2 e
  have o : 0 < ‖critical n c‖+T*‖critical n c‖ := by positivity
  obtain ⟨F,B₀,M₀⟩ := U s h le_rfl l w q o
  rw [← Nat.sub_sub_self l] at B₀
  obtain ⟨f,D₀,Q⟩ := late s b a o x h D B₀ M₀ le_rfl
  exact (last_floor s D₀ (by omega : j < n) w).not_ge
    ((mul_le_mul_of_nonneg_left Q (zero_le_one.trans d)).trans y)

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
