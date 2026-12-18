module

public import MandelbrotArea.RimReturnGapTubeRatio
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
# Relative derivatives in the presence of a comparable omitted value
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

@[expose] public def cost (T : ℝ) : ℕ → ℝ
  | 0 => T
  | i+1 => max (cost T i) (Punctures.cost 2 (cost T i))

public lemma one (t : 1 ≤ T) (i : ℕ) : 1 ≤ cost T i := by
  induction i with
  | zero => exact t
  | succ i ih => exact ih.trans (le_max_left _ _)

public theorem mark (q : 0 < ε) (t : 1 ≤ T) (v : Capacity K ε m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ} {c x y : ℂ} {S : Set ℂ} {f : ℂ → ℂ},
      0 < d → (∀ z ∈ S, dist z c ≤ K*d) → x ∈ S →
      Growth.Crossing S (ε*d) c x →
      AnalyticOnNhd ℂ f univ →
      (∀ z ∈ S, ∀ w ∈ ball z (2*(ε*d)), f w ≠ 0 ∧ f w ≠ y) →
      y ≠ 0 → ‖f c‖ ≤ T*‖y‖ → ‖y‖ ≤ T*‖f c‖ → d*‖deriv f x / f x‖ ≤ C := by
  let N := 2*m+1
  let M := cost T (N+1)
  refine ⟨max 1 (2*M^2/ε),le_max_left _ _,?_⟩
  intro d c x y S f p h l e a u b i j
  have P := mul_pos q p
  have G (n : ℕ) (z) (r : z ∈ S) (w) (s : dist z w ≤ ε*d) :
      Relative (cost T n) (Punctures.cost 2 (cost T n)) ‖f z‖ ‖y‖ ‖f w‖ ‖y‖ := by
    have H : Core z (2*(ε*d)) (ε*d) (ε*d) 2 := ⟨P,by linarith,by linarith⟩
    exact carry H (mem_closedBall_self P.le) (mem_closedBall.mpr (by rw [dist_comm];exact s))
      (one t n) (a.mono (subset_univ _)) (g:=fun _ ↦ y) analyticOnNhd_const
      (fun _ m ↦ (u _ r _ m).1) (fun _ _ ↦ b) (fun _ m ↦ (u _ r _ m).2)
  have F : ‖f x‖ ≤ cost T N*‖y‖ ∧ ‖y‖ ≤ cost T N*‖f x‖ := by
    apply Growth.propagate (P:=fun i z ↦ ‖f z‖ ≤ cost T i*‖y‖ ∧ ‖y‖ ≤ cost T i*‖f z‖)
      v p h e ⟨i,j⟩
    · intro i z m
      have b' : cost T i ≤ cost T (i+1) := le_max_left _ _
      exact ⟨m.1.trans (mul_le_mul_of_nonneg_right b' (norm_nonneg _)),
        m.2.trans (mul_le_mul_of_nonneg_right b' (norm_nonneg _))⟩
    intro i z r w _ s m
    have J := G i z r w s
    have b' : Punctures.cost 2 (cost T i) ≤ cost T (i+1) := le_max_right _ _
    exact ⟨(J.upper m.1).trans (mul_le_mul_of_nonneg_right b' (norm_nonneg _)),
      (J.lower m.2).trans (mul_le_mul_of_nonneg_right b' (norm_nonneg _))⟩
  have V := norm_pos_iff.mpr (u _ l _ (mem_ball_self (by positivity))).1
  have L : MapsTo f (ball x (ε*d)) (closedBall (f x) (2*M^2*‖f x‖)) := by
    intro z r
    have J := (G N x l z (by rw [dist_comm];exact (mem_ball.mp r).le)).upper F.1
    have E : ‖f z‖ ≤ M*‖y‖ := J.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have A : ‖y‖ ≤ M*‖f x‖ := F.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) V.le)
    have T : 1 ≤ M := one t _
    rw [mem_closedBall]
    linarith only [E,mul_le_mul_of_nonneg_left A (zero_le_one.trans T),
      mul_le_mul_of_nonneg_right (one_le_pow₀ T (n:=2)) V.le,dist_le_norm_add_norm (f z) (f x)]
  have U := Complex.norm_deriv_le_div_of_mapsTo_ball (a.differentiableOn.mono (subset_univ _)) L P
  apply le_trans _ (le_max_right _ _)
  rw [norm_div]
  field_simp at U ⊢
  linarith only [U]

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
