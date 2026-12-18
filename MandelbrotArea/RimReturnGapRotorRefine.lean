module

public import MandelbrotArea.RimReturnGapRotorRegular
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
# Refining a small derivative until a period admits a fixed disk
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

namespace Rotor
variable {θ ν μ : ℝ}

public lemma threshold (p : 0 < ε) (u : ε ≤ 1) (q : 0 < d) (s : 1 ≤ T) (v : 0 < β) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 16*θ ≤ ε ∧
      (1+(64/ε)*(T+1))*θ ≤ d/2 ∧ 8*θ*(T+1) ≤ β^2*(d/128) := by
  have E := one_pos.trans_le s
  let B : ℝ := 1+(64/ε)*(T+1)
  have P : 0 < B := by unfold B; positivity
  let θ := min (ε/16) (min ((d/2)/B) ((β^2*(d/128))/(8*(T+1))))
  have V : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have a : θ ≤ ε/16 := min_le_left _ _
  have b : θ ≤ d/2/B := (min_le_right _ _).trans (min_le_left _ _)
  have r : θ ≤ (β^2*(d/128))/(8*(T+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,V,by linarith only [u,a],by linarith only [a],?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ P).mp b
  linarith only [(le_div_iff₀ (show 0 < 8*(T+1) by positivity)).mp r]

public theorem refine_return (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(T+1) ≤ 1)
    (t : 0 < d) (z : d ≤ 1) (r : 0 < ε) (u : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {n k j : ℕ} {L η : ℝ}, Guided c n k L η →
        InfiniteReturns c → j ≤ k+1 → Witness c j L T θ →
        (∃ i m, Balanced c k i m L (T+1) κ ε (d/128)) ∨
        ∃ a ≤ j, Label c k L κ a ∧ ∃ l < a, Witness c l L T d := by
  have U := one_pos.trans_le s
  obtain ⟨β,b,g,y⟩ := small_increase r
  obtain ⟨θ,h,E,F,G,V⟩ := threshold r u t s b
  refine ⟨θ,h,E,?_⟩
  intro c n k j L η H S J W
  obtain ⟨i,l,M,A,m,D⟩ := W.grow (no_short S _) r u F
  have B : dist (critical i c) c ≤ (T+d/2)*L^2 :=
    A.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl G) (sq_nonneg _))
  have C : dist (critical i c) c ≤ (T+1)*L^2 :=
    B.trans (mul_le_mul_of_nonneg_right (by linarith only [z]) (sq_nonneg _))
  have I := l.trans J
  have K := D.label H S I (by linarith only [F,u,M]) C p q v
  by_cases X : Backward.Inverse c (critical i c) (critical m c) (i-m) ((d/128)*L^2)
  · have Z : dist (critical m c) (critical i c) ≤ β^2*((d/128)*L^2) := by
      refine D.move.trans ((mul_le_mul (mul_le_mul_of_nonneg_left M (by norm_num : (0:ℝ)≤8))
        C dist_nonneg (by positivity)).trans ?_)
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right V (sq_nonneg _)
    exact Or.inl ⟨i,m,D.pos,D.short,I,K,C,by linarith only [M,F,h],D.move,D.ratio,
      (inverse_ratio (no_short S _) X D.short b g Z).trans (mul_le_mul_of_nonneg_right y
        (norm_nonneg _)),X⟩
  have P := H.pos
  obtain ⟨a,o,Y,R⟩ := blocked H (by positivity) I D.pos D.short X
  refine Or.inr ⟨i-m,by omega,K,a,o,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < L^2 by positivity)
    linarith only [R,mul_pos t (sq_pos_of_pos P)]
  linarith only [Y,B,dist_triangle (critical a c) (critical i c) c,
    mul_pos t (sq_pos_of_pos P)]

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
