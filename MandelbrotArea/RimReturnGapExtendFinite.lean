module

public import MandelbrotArea.RimReturnGapExtendDescent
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
# Finite label packing excludes dense weak derivative radii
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

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem not_rich (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(T+1) ≤ 1) (r : 0 < R) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {n k : ℕ} {L η ξ μ : ℝ}, Guided c n k L η →
        InfiniteReturns c → R ≤ μ → μ ≤ T → ξ+2*μ ≤ T →
          ¬ Rich c k L κ 0 ξ μ θ := by
  obtain ⟨M,B⟩ := label_ceiling p (by linarith only [q])
  have G (m b : ℕ) (h : M ≤ m+b) (R : ℝ) (r : 0 < R) :
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ∀ {c : ℂ} {n k : ℕ} {L η ξ μ : ℝ}, Guided c n k L η →
          InfiniteReturns c → R ≤ μ → μ ≤ T → ξ+2*μ ≤ T →
            ¬ Rich c k L κ b ξ μ θ := by
    induction m generalizing b R with
    | zero =>
      refine ⟨1,one_pos,le_rfl,?_⟩
      intro c n k L η ξ μ H S _ _ _ N
      obtain ⟨_,_,_,I,u,P⟩ := N 1 ⟨le_rfl,by norm_num⟩
      have := B H S (I:=I) (fun i a ↦ (P i a).2)
      omega
    | succ m ih =>
      obtain ⟨d,t,z,P⟩ := ih (b+1) (by omega) R r
      obtain ⟨δ,a,l,Q⟩ := ih (b+1) (by omega) (d/1024/256) (by positivity)
      obtain ⟨θ,x,y,K⟩ := descend_interval s p q v r t z a l
      refine ⟨θ,x,y,?_⟩
      intro c n k L η ξ μ H S w o g N
      rcases K H S w o g N with U|⟨j,V,U⟩
      · exact P H S w o g U
      exact Q H S le_rfl (by linarith only [z,s]) V U
  exact G M 0 (by omega) R r

public theorem not_net (s : 1 ≤ T) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {n k : ℕ} {L η r : ℝ}, Guided c n k L η →
        InfiniteReturns c → L ≤ 2*r → r ≤ T*L → ¬ Net c k L r θ := by
  let K := 2*T^2
  have a : 1 ≤ K := by unfold K;linarith only [one_le_pow₀ s (n:=2)]
  let κ := 1/(32768*(K+1))
  have p : 0 < κ := by unfold κ; positivity
  have q : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [a]
  have v : 1024*κ*(K+1) ≤ 1 := by unfold κ;field_simp;norm_num
  obtain ⟨θ,b,_,F⟩ := not_rich a p q v (show (0:ℝ)<1/4 by norm_num)
  refine ⟨θ,b,?_⟩
  intro c n k L η r H S u e N
  have P := H.pos
  let μ := r^2/L^2
  have G : μ*L^2 = r^2 := div_mul_cancel₀ _ (sq_pos_of_pos P).ne'
  have D : 1/4 ≤ μ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos P)
    linarith only [G,pow_le_pow_left₀ P.le u 2]
  have O : 0+2*μ ≤ K := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos P)
    unfold K
    linarith only [G,pow_le_pow_left₀ (by linarith only [P,u] : 0 ≤ r) e 2]
  apply F H S D (by linarith only [D,O]) O
  intro t w
  rw [zero_add,mul_assoc,G]
  obtain ⟨j,h,V⟩ := N t w
  exact ⟨j,h,V,∅,by simp⟩

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
