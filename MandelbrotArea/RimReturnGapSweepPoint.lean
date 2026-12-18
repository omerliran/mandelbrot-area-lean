module

public import MandelbrotArea.RimReturnGapSweepDisk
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
# Keeping the planar location of each obstruction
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

@[expose] public def AtPoint (c x : ℂ) (j : ℕ) (L ε : ℝ) :=
  ‖dyn c j‖ ≤ ε ∧ dist (critical j c) x ≤ ε*L^2

public theorem retain (s : InfiniteReturns c) (p : 1 ≤ T) (a : 16*θ ≤ 1)
    (b : θ*(1+136*(T+1)) ≤ ε) (v : ε ≤ 1)
    (h : AtPoint c x j L θ) (u : dist x c ≤ T*L^2) :
    ∃ i ≤ j, AtPoint c x i L ε ∧ ‖dyn c i‖ ≤ θ ∧
      ∃ m, Drop c i m 1 ∧ dist (critical m c) (critical i c) ≤ ε*L^2 ∧
        dist (critical m c) x ≤ ε*L^2 := by
  obtain ⟨i,l,o,d,m,D⟩ := RigidReturn.descend (no_short s j) (by linarith only [h.1,a])
  have f := (norm_nonneg _).trans h.1
  have w := zero_le_one.trans p
  have t : θ ≤ ε := by linarith only [b,f,show 0 ≤ θ*T by positivity]
  have X : dist (critical j c) c ≤ (T+1)*L^2 := by
    linarith only [dist_triangle (critical j c) x c,u,h.2,
      mul_le_mul_of_nonneg_right (t.trans v) (sq_nonneg L)]
  have V : dist (critical i c) (critical j c) ≤ (128*θ*(T+1))*L^2 := by
    rw [mul_assoc (128*θ)]
    exact d.trans (mul_le_mul (by gcongr;exact h.1) X dist_nonneg (by positivity))
  have M : dist (critical i c) x ≤ (θ+128*θ*(T+1))*L^2 := by
    linarith only [dist_triangle (critical i c) (critical j c) x,h.2,V]
  have z : θ+128*θ*(T+1) ≤ ε := by
    linarith only [b,show 0 ≤ θ*(T+1) by positivity]
  have J := M.trans (mul_le_mul_of_nonneg_right z (sq_nonneg L))
  have A : dist (critical i c) c ≤ (T+1)*L^2 := by
    linarith only [dist_triangle (critical i c) x c,u,J,mul_le_mul_of_nonneg_right v (sq_nonneg L)]
  have O := o.trans h.1
  have Y : dist (critical m c) (critical i c) ≤ (8*θ*(T+1))*L^2 := by
    rw [mul_assoc (8*θ)]
    exact D.move.trans (mul_le_mul (by gcongr) A dist_nonneg (by positivity))
  refine ⟨i,l,⟨O.trans t,J⟩,O,m,D,Y.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
    linarith only [b,f,show 0 ≤ θ*(T+1) by positivity]
  linarith only [Y,M,dist_triangle (critical m c) (critical i c) x,
    mul_le_mul_of_nonneg_right b (sq_nonneg L)]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
