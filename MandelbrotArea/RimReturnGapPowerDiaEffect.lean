module

public import MandelbrotArea.RimReturnGapPowerDiaFork
public import MandelbrotArea.SurgeryResidualProductTiming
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
# Transferring both a derivative drop and the precritical budget across the disk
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

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

open Surgery.LocalProduct
variable {V₀ : ℝ}

public structure Control (c : ℂ) (n i j k : ℕ) (z : ℂ) (A ε V₀ : ℝ) : Prop where
  near : dist (critical (i-k) c) z ≤ ε*‖critical (n-k) c‖
  drop : A*‖dyn c (i-k)‖ < ‖dyn c (n-k)‖
  phase : ∀ y ∈ zeros c n, dist (critical (i-k) c) z ≤ V₀*(dist y c*‖dyn c (n-k)‖)
  cost : ∀ y ∈ zeros c n, A*(‖critical j c‖^2*‖dyn c (i-k)‖) < dist y c*‖dyn c (n-k)‖

public theorem effect (s : InfiniteReturns c) (d : 0 < δ) (p : 0 < C) (a : 0 < A)
    (r : ‖critical n c‖ ≤ 2*R)
    (f : Similar c n i k z R δ C) (h : Witness c n i j K V₀)
    (b : A*C*Span.scaleCost ≤ K)
    (e : 8*C*dist (critical i c) (critical n c) ≤ ε*δ*‖critical n c‖) (t : 0 < ε) :
    Control c n i j k z A ε (C*V₀) := by
  obtain ⟨u,_,y,g⟩ := f
  have q := norm_pos_iff.mpr (s.nonzero n)
  have o := norm_pos_iff.mpr (s.nonzero (n-k))
  have G {B : ℝ} (D : ℝ) (z : 0 ≤ D) (H : A*C*D*‖dyn c i‖ < B*‖dyn c n‖) :
      A*(D*‖dyn c (i-k)‖) < B*‖dyn c (n-k)‖ := by
    apply lt_of_mul_lt_mul_right _ q.le
    linarith only [mul_lt_mul_of_pos_right H o,mul_le_mul_of_nonneg_left u (mul_nonneg a.le z)]
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ q
    have H : 4*C*dist (critical i c) (critical n c) ≤ ε*δ*R := by
      linarith only [e,mul_le_mul_of_nonneg_left r (mul_pos t d).le]
    linarith only [mul_le_mul_of_nonneg_right H o.le,mul_le_mul_of_nonneg_left g t.le,
      y]
  · have w := Surgery.ResidualProduct.witness_ratio s.exceptional_mem.2 h
    have H : A*C*1*‖dyn c i‖ < 1*‖dyn c n‖ := by
      apply lt_of_mul_lt_mul_left _ (zero_le_one.trans Span.scale_one)
      linarith only [w,mul_le_mul_of_nonneg_right b (norm_nonneg (dyn c i))]
    simpa only [one_mul] using G (B:=1) 1 zero_le_one H
  · intro y₀ J
    apply le_of_mul_le_mul_right _ q
    linarith only [y,mul_le_mul_of_nonneg_right (h.2.1 y₀ J) (mul_pos p o).le]
  intro y₀ J
  apply G (B:=dist y₀ c) _ (sq_nonneg _)
  have w := h.2.2 y₀ J
  have H : A*C ≤ K := (le_mul_of_one_le_right (mul_pos a p).le Span.scale_one).trans b
  linarith only [w,mul_le_mul_of_nonneg_right H
    (show 0 ≤ ‖critical j c‖^2*‖dyn c i‖ by positivity)]

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
