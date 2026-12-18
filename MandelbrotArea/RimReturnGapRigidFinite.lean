module

public import MandelbrotArea.RimReturnGapRigidStage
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
# Finite exhaustion of shorter labels with radius-dependent accuracy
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

public theorem finite (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(2*T^2+1) ≤ 1)
    {e : ℝ → ℝ} (w : ∀ α > 0, 0 < e α) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ U : Finset ℝ, (∀ α ∈ U, 0 < α ∧ α ≤ 1) ∧
      ∀ {c : ℂ} {n k : ℕ} {L η r : ℝ}, Guided c n k L η →
        InfiniteReturns c → L ≤ 2*r → r ≤ T*L → Net c k L r θ →
        ∃ α ∈ U, Stationary c k L κ T α (e α) := by
  classical
  obtain ⟨M,B⟩ := label_ceiling p (by linarith only [q])
  have G (m b : ℕ) (h : M ≤ m+b) :
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ U : Finset ℝ, (∀ α ∈ U, 0 < α ∧ α ≤ 1) ∧
        ∀ {c : ℂ} {n k : ℕ} {L η r : ℝ}, Guided c n k L η →
          InfiniteReturns c → L ≤ 2*r → r ≤ T*L → NetWith c k L r θ κ b →
          ∃ α ∈ U, Stationary c k L κ T α (e α) := by
    induction m generalizing b with
    | zero =>
      refine ⟨1,one_pos,le_rfl,∅,by simp,?_⟩
      intro c n k L η r H S _ _ N
      obtain ⟨_,_,_,I,u,P⟩ := N 1 ⟨le_rfl,by norm_num⟩
      have := B H S (I:=I) (fun i a ↦ (P i a).2)
      omega
    | succ m ih =>
      obtain ⟨d,t,z,U,P,D⟩ := ih (b+1) (by omega)
      have V : 0 < (d/1024)/32 := by positivity
      obtain ⟨θ,a,g,Y⟩ := stage s p q v t z (w _ V)
      refine ⟨θ,a,g,insert ((d/1024)/32) U,?_,?_⟩
      · intro α l
        rcases Finset.mem_insert.mp l with rfl|o
        · exact ⟨V,by linarith only [z]⟩
        exact P α o
      intro c n k L η r H S l o N
      rcases Y H S l o N with X|X
      · exact ⟨_,Finset.mem_insert_self _ _,X⟩
      obtain ⟨α,i,Q⟩ := D H S l o X
      exact ⟨_,Finset.mem_insert_of_mem i,Q⟩
  obtain ⟨θ,a,g,U,P,D⟩ := G M 0 (by omega)
  exact ⟨θ,a,g,U,P,fun H S l o N ↦ D H S l o (N.start κ)⟩

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
