module

public import MandelbrotArea.RimReturnGapRingTerminal
public import MandelbrotArea.RescaleShieldSamples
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
# A terminal critical image is small on both sides of a time cut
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Exterior.before (h : Exterior c k i B) (s : c ∉ attracting)
    (t : 0 < B) (o : m < k-i-1) : B*‖critical i c‖ < scaleCost*‖critical m c‖ := by
  obtain ⟨x,⟨l,a,e⟩,v⟩ := first_root s m
  have J := (h _ (by omega) _ e).trans_le v
  rw [sqsize,← critical_eq,← mul_pow] at J
  have p := one_pos.trans_le scale_one
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow scaleCost]
  exact J.trans_le (mul_le_mul_of_nonneg_right
    (le_self_pow₀ scale_one (by norm_num : 2 ≠ 0)) (sq_nonneg _))

public lemma Exterior.after (h : Exterior c k i B) (t : 0 < B)
    (e : (quad c)^[k] y = 0) (d : Tracks c y k A)
    (l : i < j) (u : j < k) : B*‖critical i c‖ < A*‖critical j c‖ := by
  have F : (quad c)^[k-(j+1)] ((quad c)^[j+1] y) = 0 := by
    rwa [← iterate_add_apply,Nat.sub_add_cancel (show j+1 ≤ k by omega)]
  have J := h _ (by omega) _ F
  rw [sqsize,← critical_eq,← mul_pow,iterate_succ_apply',dist_eq_norm,quad,
    add_sub_cancel_right,norm_pow] at J
  exact ((sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp J).trans_le (d _ u).2

public lemma Exterior.half (h : Exterior c k i B) (s : c ∉ attracting)
    (t : scaleCost ≤ B) : k ≤ 2*i+1 := by
  by_contra! l
  exact (h.before s ((one_pos.trans_le scale_one).trans_le t)
    (show i < k-i-1 by omega)).not_ge (mul_le_mul_of_nonneg_right t (norm_nonneg _))

public theorem Exterior.cut (h : Exterior c k i B) (s : c ∉ attracting)
    (t : 1 ≤ T) (u : scaleCost*T ≤ B) (v : A*T ≤ B)
    (e : (quad c)^[k] y = 0) (d : Tracks c y k A) (g : 1 ≤ A) :
    k ≤ 2*i+1 ∧ (∀ m < k-i-1, T*‖critical i c‖ < ‖critical m c‖) ∧
      ∀ j > i, j < k → T*‖critical i c‖ < ‖critical j c‖ := by
  have p := one_pos.trans_le scale_one
  have U := (le_mul_of_one_le_right p.le t).trans u
  have q := p.trans_le U
  refine ⟨h.half s U,?_,?_⟩
  · intro m l
    apply lt_of_mul_lt_mul_left _ p.le
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans_lt (h.before s q l)
  intro j l r
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans g)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right v (norm_nonneg _)).trans_lt (h.after q e d l r)

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
