module

public import MandelbrotArea.RimReturnGapExtendSupply
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# A first entrance with a weak derivative has little room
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Factor
open Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public lemma thin (h : Marked c y k L T) (t : 1 ≤ T)
    (s : InfiniteReturns c) (p : 0 < L) (q : 0 < ε)
    (l : i < k) (u : ‖(quad c)^[i] y‖ ≤ R)
    (v : ∀ j < i, R ≤ ‖(quad c)^[j] y‖)
    (b : 0 < R) (a : R ≤ 2*T*L) (N : ‖dyn c i‖*L ≤ ε) :
    R-‖(quad c)^[i] y‖ ≤ loss T*ε*L := by
  rcases u.eq_or_lt with d|d
  · rw [d,sub_self]
    have := loss_pos t
    positivity
  have U (j) (g : j < i) :
      R ≤ ‖(quad c)^[j] y‖ ∧ R-‖(quad c)^[i] y‖ ≤
        dist ((quad c)^[j] y) ((quad c)^[i] y) := by
    have X := dist_triangle ((quad c)^[j] y) ((quad c)^[i] y) 0
    rw [dist_zero_right,dist_zero_right] at X
    exact ⟨v j g,by linarith only [v j g,X]⟩
  have G := Gap.derivative (no_short s _) (sub_pos.mpr d) b (by linarith only [b]) rfl U
  have B : ‖mulAt c y i‖*L ≤ T*ε := by
    linarith only [mul_le_mul_of_nonneg_left N (zero_le_one.trans t),
      mul_le_mul_of_nonneg_right (h.portion i l.le) p.le]
  have V : 4*(dist y c+8*R^2) ≤ 4*(T+32*T^2)*L^2 := by
    linarith only [h.near,pow_le_pow_left₀ b.le a 2]
  have J := price_pos
  unfold loss
  linarith only [G,mul_le_mul_of_nonneg_right V (mul_nonneg (norm_nonneg (mulAt c y i)) J.le),
    mul_le_mul_of_nonneg_right B (show 0 ≤ 4*(T+32*T^2)*L*price by positivity)]


public theorem absent (s : 1 ≤ T) (a : 0 < α) (u : α ≤ 1/2) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {n k : ℕ} {L η r : ℝ}, Guided c n k L η →
        InfiniteReturns c → L ≤ 2*r → r ≤ T*L →
        ∃ z ∈ Icc (1:ℝ) 2, ∀ j ≤ k+1, ¬ AtRadius c j L ((1+z*α)*r^2) θ := by
  let K := 2*T^2
  have l : 1 ≤ K := by unfold K;linarith only [one_le_pow₀ s (n:=2)]
  let κ := 1/(32768*(K+1))
  have p : 0 < κ := by unfold κ; positivity
  have q : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [l]
  have v : 1024*κ*(K+1) ≤ 1 := by unfold κ;field_simp;norm_num
  obtain ⟨θ,b,_,F⟩ := not_rich l p q v (show 0 < α/4 by positivity)
  refine ⟨θ,b,?_⟩
  intro c n k L η r H S y e
  have P := H.pos
  let ξ := r^2/L^2
  have G : ξ*L^2 = r^2 := div_mul_cancel₀ _ (sq_pos_of_pos P).ne'
  have D : 1/4 ≤ ξ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos P)
    linarith only [G,pow_le_pow_left₀ P.le y 2]
  have O : 2*ξ ≤ K := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos P)
    unfold K
    linarith only [G,pow_le_pow_left₀ (by linarith only [P,y] : 0 ≤ r) e 2]
  have X : α/4 ≤ α*ξ := by linarith only [mul_le_mul_of_nonneg_left D a.le]
  have Y : ξ+2*(α*ξ) ≤ K := by
    linarith only [O,mul_le_mul_of_nonneg_right u (by linarith only [D] : 0 ≤ ξ)]
  by_contra! B
  apply F (Base.of_guided H) S X (by linarith only [D,Y,X,a]) Y
  intro z w
  rw [show (ξ+z*(α*ξ))*L^2 = (1+z*α)*r^2 by rw [← G];ring]
  obtain ⟨j,h,V⟩ := B z w
  exact ⟨j,h,V,∅,by simp⟩

end Factor

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
