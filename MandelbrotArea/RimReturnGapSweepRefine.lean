module

public import MandelbrotArea.RimReturnGapSweepPoint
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
# A patch near a given target or one more longer label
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

@[expose] public def Nearby (c y : ℂ) (k : ℕ) (L κ : ℝ) (b : ℕ) (α ε : ℝ) :=
  ∃ q x, Patch c k q x L κ α ε ∧ dist x y ≤ ε*L^2 ∧ High c k L κ b q

public theorem refine_point (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(T+1) ≤ 1)
    (a : 0 < α) (b : 0 < ε) (z : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c x : ℂ} {k j l : ℕ} {L : ℝ}, Base c k L →
        InfiniteReturns c → j ≤ k+1 → AtPoint c x j L θ → dist x c ≤ T*L^2 → High c k L κ l j →
        Nearby c x k L κ l α ε ∨ ∃ i ≤ j, High c k L κ (l+1) i ∧
          ‖dyn c i‖ ≤ 1024*α ∧ dist (critical i c) x ≤ (ε+16*α)*L^2 := by
  let θ := ε/(1+136*(T+1))
  have g : 0 < θ := by unfold θ; positivity
  have h : θ*(1+136*(T+1)) ≤ ε := (div_mul_cancel₀ _ (by positivity)).le
  have j : θ ≤ ε := by linarith only [h,g,show 0 ≤ θ*T by positivity]
  have r : 16*θ ≤ 1 := by linarith only [z,h,g,show 0 ≤ θ*T by positivity]
  refine ⟨θ,g,j.trans z,?_⟩
  intro c x k j' l₀ L H S J W U V
  obtain ⟨i,l,M,A,m,D,t,d⟩ := retain S s r h z W U
  have X : dist (critical i c) c ≤ (T+1)*L^2 := by
    linarith only [U,M.2,dist_triangle (critical i c) x c,mul_le_mul_of_nonneg_right z (sq_nonneg L)]
  have I := l.trans J
  have K := Base.label D H S I (by linarith only [A,r]) X p q v
  by_cases Q : Backward.Inverse c (critical i c) (critical m c) (i-m) (16*α*L^2)
  · have F : (quad c)^[i-m] (critical m c) = critical i c := by
      rw [critical_eq,critical_eq,← iterate_add_apply,Nat.sub_add_cancel D.short.le]
    exact Or.inl ⟨i-m,critical m c,⟨K,⟨i,m,rfl,rfl,I,D,M.1⟩,by rwa [F],
      by rw [F,dist_comm]; exact t⟩,d,V.mono ((Nat.sub_le _ _).trans l)⟩
  have P := H.pos
  obtain ⟨o,J',Y,R⟩ := Base.blocked H (by positivity) I D.pos D.short Q
  refine Or.inr ⟨o,by omega,(V.mono ((Nat.sub_le _ _).trans l)).insert K J',?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < L^2 by positivity)
    linarith only [R]
  linarith only [M.2,Y,dist_triangle (critical o c) (critical i c) x]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
