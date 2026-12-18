module

public import MandelbrotArea.RimReturnGapBranchesBounds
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
# Strong but arbitrarily small derivatives at localized early encounters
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

public lemma slopes (s : InfiniteReturns c) (H : Base c n (α*‖critical n c‖)) (a : 0 < α)
    (A : ContactsAtScale.Hit c n m R g v) (d : 0 < δ) (o : δ ≤ 1-‖v‖)
    (b : β ≤ 1) (x : δ*‖critical n c‖ ≤ R) (y : R ≤ β*‖critical n c‖) :
    δ^2 ≤ 64*‖critical n c‖*‖dyn c m‖ ∧ α^2*‖critical n c‖*‖dyn c m‖ ≤ 64*β ∧
      α*δ^2 ≤ 32*‖dyn c (m+1)‖ ∧ α^2*‖dyn c (m+1)‖ ≤ 256*β := by
  have p := norm_pos_iff.mpr (s.no_center n)
  have z := A.chart.pos
  have e : R ≤ ‖critical n c‖ := y.trans (mul_le_of_le_one_left p.le b)
  have D : δ^2 ≤ 64*‖critical n c‖*‖dyn c m‖ := by
    apply le_of_mul_le_mul_left _ p
    have W := pow_le_pow_left₀ (by positivity)
      (show ‖critical n c‖+R ≤ 2*‖critical n c‖ by linarith only [e]) 2
    linarith only [floor s.exceptional_mem.2 A o,mul_le_mul_of_nonneg_left x d.le,
      mul_le_mul_of_nonneg_right W (norm_nonneg (dyn c m))]
  have F : α^2*‖critical n c‖*‖dyn c m‖ ≤ 64*β := by
    apply le_of_mul_le_mul_left _ p
    linarith only [cap H le_rfl A,y]
  refine ⟨D,F,?_,?_⟩
  · rw [Rescaling.critical_step]
    linarith only [mul_le_mul_of_nonneg_left D a.le,
      mul_le_mul_of_nonneg_right (H.earlier m A.prior.le) (norm_nonneg (dyn c m))]
  have J : ‖critical m c‖ ≤ 2*‖critical n c‖ := by
    have G := dist_triangle (critical m c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at G
    linarith only [A.interior,e,G]
  rw [Rescaling.critical_step]
  linarith only [F,mul_le_mul_of_nonneg_right J (show 0 ≤ α^2*‖dyn c m‖ by positivity)]

public lemma reflected (s : InfiniteReturns c) (A : ContactsAtScale.Hit c n m R g v)
    (d : 0 < δ) (o : δ ≤ 1-‖v‖) (u : R ≤ ‖critical n c‖)
    (l : i+1 = n-m) (X : δ^2 ≤ 64*‖critical n c‖*‖dyn c m‖)
    (Y : α^2*‖critical n c‖*‖dyn c m‖ ≤ 64) :
    α^2*δ^3*‖dyn c (n+1)‖ ≤ 256*‖dyn c (i+1)‖ ∧
      δ^3*‖dyn c (i+1)‖ ≤ 256*‖dyn c (n+1)‖ ∧
      δ^3*‖critical i c‖ ≤ 32*‖critical n c‖ := by
  obtain ⟨F,H⟩ := carry A l d o
  have p := norm_pos_iff.mpr (s.no_center n)
  have E : δ^3*‖dyn c (i+1)‖ ≤ 256*‖dyn c (n+1)‖ := by
    rw [Rescaling.critical_step c n]
    linarith only [mul_le_mul_of_nonneg_left F p.le,mul_le_mul_of_nonneg_right X
      (show 0 ≤ δ*‖dyn c (i+1)‖ by positivity)]
  refine ⟨?_,E,?_⟩
  · rw [Rescaling.critical_step c n]
    linarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ α^2*‖critical n c‖ by positivity),
      mul_le_mul_of_nonneg_right Y (norm_nonneg (dyn c (i+1)))]
  have J : ‖critical i c‖^2*δ^2*‖dyn c n‖ ≤ ‖critical n c‖*‖dyn c (i+1)‖ := by
    rw [Rescaling.critical_step]
    linarith only [mul_le_mul_of_nonneg_left (A.rate s.exceptional_mem.2 l) (norm_nonneg (critical i c)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le o 2)
        (show 0 ≤ ‖critical i c‖^2*‖dyn c n‖ by positivity),
      mul_le_mul_of_nonneg_right u (show 0 ≤ ‖critical i c‖*‖dyn c i‖ by positivity)]
  rw [Rescaling.critical_step c n] at E
  have v : δ ≤ 1 := by linarith only [o,norm_nonneg v]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short s n).nonzero)
  linarith only [mul_le_mul_of_nonneg_left E p.le,mul_le_mul_of_nonneg_left J
    (show 0 ≤ δ^3 by positivity),mul_le_mul_of_nonneg_right v
    (show 0 ≤ δ^5*‖critical i c‖^2*‖dyn c n‖ by positivity),
    show 0 ≤ ‖critical n c‖^2*‖dyn c n‖ by positivity]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
