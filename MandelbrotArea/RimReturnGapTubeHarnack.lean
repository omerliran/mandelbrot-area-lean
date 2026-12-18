module

public import MandelbrotArea.RimReturnGapTubeScale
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
# Harnack interpolation along finite chains of disks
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

/-- The logarithms of two nonvanishing functions can be propagated
together when the second modulus is controlled by the first logarithm. -/
public theorem chain (p : 0 < d) (q : 0 < ε) (u : 0 < T) (b : 0 < B)
    (v : Capacity K ε m) (t : ∀ z ∈ S, dist z c ≤ K*d)
    (o : c ∈ S) (l : Growth.Crossing S (ε*d) c x)
    (f : ∀ z ∈ S, AnalyticOnNhd ℂ F (ball z (4*(ε*d))))
    (g : ∀ z ∈ S, AnalyticOnNhd ℂ G (ball z (2*(ε*d))))
    (w : ∀ z ∈ S, ∀ y ∈ ball z (4*(ε*d)), 1 < B*‖F y‖)
    (a : ∀ z ∈ S, ∀ y ∈ ball z (2*(ε*d)), G y ≠ 0)
    (j : ∀ z ∈ S, ∀ y ∈ ball z (2*(ε*d)), ‖G y‖ ≤ T*Real.log (B*‖F y‖)) :
    let Q := (T*3^(2*m+2)+1) * Real.log (B*‖F c‖)
    ‖G x‖ < Q ∧ Real.log Q - Real.log ‖G c‖ ≤ 3^(2*m+1)*(Real.log Q - Real.log ‖G x‖) := by
  let N := 2*m+1
  let W (z : ℂ) := Real.log (B*‖F z‖)
  let Q := (T*3^(N+1)+1) * W c
  let X (z : ℂ) := Real.log Q - Real.log ‖G z‖
  have O : 0 < W c := Real.log_pos (w _ o _ (mem_ball_self (by positivity)))
  have J (i : ℕ) (r : i ≤ N+1) :
      T * (3^i * W c) < Q := by
    have V := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) r
    unfold Q
    linarith only [O,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right V O.le) u.le]
  have Z : ‖G c‖ < Q := by
    have L := J 0 (Nat.zero_le _)
    rw [pow_zero,one_mul] at L
    exact (j _ o _ (mem_ball_self (by positivity))).trans_lt L
  have M : 0 ≤ X c := sub_nonneg.mpr (Real.log_le_log
    (norm_pos_iff.mpr (a _ o _ (mem_ball_self (by positivity)))) Z.le)
  let P (i : ℕ) (z : ℂ) := i ≤ N →
    W z ≤ 3^i*W c ∧ ‖G z‖ < Q ∧ 0 ≤ X z ∧ X c ≤ 3^i*X z
  change ‖G x‖ < Q ∧ X c ≤ 3^N*X x
  suffices P N x from ⟨(this le_rfl).2.1,(this le_rfl).2.2.2⟩
  apply Growth.propagate (P:=P) v p t l
  · intro _
    simpa only [pow_zero,one_mul] using And.intro (le_refl (W c)) ⟨Z,M,le_refl (X c)⟩
  · intro i z h y
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h (by omega)
    have V : (3:ℝ)^i ≤ 3^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right V O.le),h₂,h₃,
      h₄.trans (mul_le_mul_of_nonneg_right V h₃)⟩
  intro i z h y _ e I k
  obtain ⟨h₁,_,_,h₄⟩ := I (by omega)
  have H (y : ℂ) (r : y ∈ ball z (2*(ε*d))) : W y ≤ 3^(i+1)*W c := by
    have L : dist z y < 2*(ε*d) := by rw [dist_comm];exact mem_ball.mp r
    have Z := PhaseFlat.logarithm b (by positivity)
      (show y ∈ ball z (4*(ε*d)) by rw [mem_ball,dist_comm];linarith only [L,mul_pos q p])
      (T:=1) (by linarith only [L]) (f _ h) (w _ h)
    change W y ≤ (1+2*1)*W z at Z
    rw [pow_succ]
    linarith only [Z,h₁]
  have R (y) (r : y ∈ ball z (2*(ε*d))) : ‖G y‖ < Q :=
    ((j _ h y r).trans (mul_le_mul_of_nonneg_left (H _ r) u.le)).trans_lt (J _ (by omega))
  have V : y ∈ ball z (2*(ε*d)) := by rw [mem_ball,dist_comm];linarith only [e,mul_pos q p]
  have U : 0 ≤ X y := sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (a _ h _ V)) (R _ V).le)
  have F₀ := Ramified.lower_norm (g _ h) (a _ h) R V
  have W₀ : 1+2*dist z y/(2*(ε*d)-dist z y) ≤ 3 :=
    by have := (div_le_iff₀ (show 0 < 2*(ε*d)-dist z y by linarith only [e,mul_pos q p])).mpr
         (show 2*dist z y ≤ 2*(2*(ε*d)-dist z y) by linarith only [e])
       linarith only [this]
  have A : X z ≤ 3*X y := F₀.trans (mul_le_mul_of_nonneg_right W₀ U)
  refine ⟨H _ V,R _ V,U,h₄.trans ?_⟩
  rw [pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left A (by positivity)

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
