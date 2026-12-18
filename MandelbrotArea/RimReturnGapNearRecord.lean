module

public import MandelbrotArea.RimReturnGapNearSlope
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
# A short return with multiplier bounded above by a prescribed factor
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

namespace NearlyNeutral
variable {N : ℕ}

public lemma ratio (v : C*ε = 16*(T+1)) (p : 0 < L) (u : 0 < ε)
    (h : C*A*L^2 ≤ C*B*L^2 + 8*A*((T+1)*L^2)) (a : 0 ≤ A) (z : 1 ≤ T)
    (l : ε ≤ 1) :
    A ≤ (1+ε)*B := by
  have k := show 0 < T+1 by linarith only [z]
  apply le_of_mul_le_mul_left _ (show 0 < 16*(T+1)*L^2 by positivity)
  have Y := mul_le_mul_of_nonneg_left h u.le
  have W : 16*(T+1)*A*L^2 ≤ 16*(T+1)*B*L^2 + 8*ε*A*((T+1)*L^2) := by
    rw [← v]
    linarith only [Y]
  linarith only [W,mul_le_mul_of_nonneg_left W u.le,
    mul_le_mul_of_nonneg_right l (show 0 ≤ ε*A*(T+1)*L^2 by positivity)]

public theorem record (t : 1 ≤ T) (e : 0 < ε) (w : ε ≤ 1) (d : 0 < δ) (f : δ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {j : ℕ} {L : ℝ},
      InfiniteReturns c → 0 < L → AtPoint c x j L θ → dist x c ≤ T*L^2 →
      ∃ i ≤ j, 16*‖dyn c i‖ ≤ δ ∧ dist (critical i c) x ≤ δ/2*L^2 ∧
        ∃ m, Drop c i m ε ∧ dist (critical m c) x ≤ δ*L^2 ∧
          dist (critical m c) (critical i c) ≤ δ*L^2 := by
  let C := 16*(T+1)/ε
  have t₀ := one_pos.trans_le t
  have p : 0 < C := by unfold C;positivity
  have g : C*ε = 16*(T+1) := div_mul_cancel₀ _ e.ne'
  have M : 16*(T+1) ≤ C := g.symm.le.trans (mul_le_of_le_one_right p.le w)
  let θ := (δ/2)/(1+C)
  have o : 0 < θ := by unfold θ;positivity
  have k : (1+C)*θ = δ/2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨θ,o,?_⟩
  intro c x j L s P h z
  let F := fun i ↦ dist (critical i c) x+C*‖dyn c i‖*L^2
  have H : j ∈ Finset.range (j+1) := Finset.mem_range.mpr (by omega)
  obtain ⟨i,u,W⟩ := Finset.exists_min_image _ F ⟨j,H⟩
  have J : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp u)
  have A : F i ≤ δ/2*L^2 := by
    apply (W j H).trans
    unfold F
    linarith only [h.2,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.1 p.le) (sq_nonneg L),congrArg (fun v ↦ v*L^2) k]
  unfold F at A
  have X : dist (critical i c) x ≤ δ/2*L^2 :=
    (le_add_of_nonneg_right (by positivity)).trans A
  have B : C*‖dyn c i‖ ≤ δ/2 := le_of_mul_le_mul_right
    ((le_add_of_nonneg_left dist_nonneg).trans A) (sq_pos_of_pos P)
  have Q := (mul_le_mul_of_nonneg_right M (norm_nonneg (dyn c i))).trans B
  have Y : 16*‖dyn c i‖ ≤ δ := by linarith only [Q,d,show 0 ≤ T*‖dyn c i‖ by positivity]
  have K : dist (critical i c) c ≤ (T+1)*L^2 := by
    linarith only [dist_triangle (critical i c) x c,X,z,
      mul_le_mul_of_nonneg_right f (sq_nonneg L),sq_nonneg L]
  obtain ⟨m,_,l,_,b,D⟩ := short_step (no_short s i) (Y.trans f)
  have I := b.trans (mul_le_mul_of_nonneg_left K (by positivity))
  have E : dist (critical m c) (critical i c) ≤ δ/2*L^2 := by
    linarith only [I,mul_le_mul_of_nonneg_right Q (sq_nonneg L),mul_pos d (sq_pos_of_pos P)]
  have Z : ‖dyn c i‖ ≤ (1+ε)*‖dyn c m‖ := by
    apply ratio g P e _ (norm_nonneg _) t w
    have V := W m (Finset.mem_range.mpr (by omega))
    unfold F at V
    linarith only [V,I,dist_triangle (critical m c) (critical i c) x]
  refine ⟨i,J,Y,X,m,⟨D (Z.trans (mul_le_mul_of_nonneg_right
      (by linarith only [w]) (norm_nonneg _))),Z,b⟩,?_,?_⟩
  · linarith only [E,X,dist_triangle (critical m c) (critical i c) x]
  linarith only [E,mul_pos d (sq_pos_of_pos P)]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
