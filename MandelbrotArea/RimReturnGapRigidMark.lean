module

public import MandelbrotArea.RimReturnGapTimeSupply
public import MandelbrotArea.RimReturnGapRotorParabolic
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
# The marked orbit and its displacement and derivative estimates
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

@[expose] public def NoTwelve (c : ℂ) :=
  ¬∃ A : ℝ, 0 < A ∧ Supply c A

@[expose] public def Excluded (c : ℂ) (δ A : ℝ) :=
  ∀ {k : ℕ} {z : ℂ}, 0 < k → ‖z‖ < δ → ¬Slow c z k A 12

public lemma NoTwelve.exclude (h : NoTwelve c) (p : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ Excluded c δ A := by
  have v : ¬Supply c A := fun a ↦ h ⟨A,p,a⟩
  unfold Supply at v
  push Not at v
  obtain ⟨δ,u,e⟩ := v
  exact ⟨δ,u,fun m w ↦ e _ m _ w⟩

public structure Marked (c y : ℂ) (k : ℕ) (L T : ℝ) : Prop where
  root : (quad c)^[k] y = 0
  near : dist y c ≤ T*L^2
  distance : ∀ i ≤ k,
    dist ((quad c)^[i] y) (critical i c) ≤ T*‖dyn c i‖*L^2
  finish : ∀ i ≤ k, ‖mulAt c ((quad c)^[i] y) (k-i)‖*‖dyn c i‖*L ≤ T
  portion : ∀ i ≤ k, ‖mulAt c y i‖ ≤ T*‖dyn c i‖

public theorem marked (p : 0 < η) (q : η < 1) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n k : ℕ} {L : ℝ},
      InfiniteReturns c → Guided c n k L η → ∃ y, Marked c y k L T := by
  let T := 1 + Rotor.reach η + Rotor.barrier η + 4096/η^4
  have e : 0 < Rotor.reach η := by unfold Rotor.reach; positivity
  have d : 0 < Rotor.barrier η := by
    have := one_pos.trans_le (stretch_one p q)
    unfold Rotor.barrier
    positivity
  have t : 1 ≤ T := by unfold T; linarith only [e,d,show 0 < 4096/η^4 by positivity]
  have a : Rotor.reach η ≤ T := by unfold T;linarith only [d,show 0 < 4096/η^4 by positivity]
  have b : Rotor.barrier η ≤ T := by unfold T;linarith only [e,show 0 < 4096/η^4 by positivity]
  have u : 4096/η^4 ≤ T := le_add_of_nonneg_left (by positivity)
  refine ⟨T,t,?_⟩
  intro c n k L S H
  obtain ⟨y,z,F⟩ := Rotor.marking H (no_short S _)
  refine ⟨y,z,?_,?_,?_,?_⟩
  · have m := (F 0 (Nat.zero_le _)).1
    rw [show ‖dyn c 0‖ = 1 by simp [dyn,orbit],mul_one,critical_eq,
      iterate_zero_apply,iterate_zero_apply] at m
    exact m.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))
  · intro i l
    exact (F _ l).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a (norm_nonneg _)) (sq_nonneg _))
  · intro i l
    linarith only [Rotor.mark_slope H l (F _ l).2.1 (F _ le_rfl).2.2,b,t]
  intro i l
  apply le_trans _ (mul_le_mul_of_nonneg_right u (norm_nonneg (dyn c i)))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [(F _ l).2.2]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
