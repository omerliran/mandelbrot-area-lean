module

public import MandelbrotArea.RimReturnGapPowerContactWide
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
# Distortion between the two interior marks of a return disk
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

public theorem transport (d : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ} {z u : ℂ},
      AnalyticOnNhd ℂ f Renorm.disk → InjOn f Renorm.disk →
      ‖z‖ ≤ 1-δ → ‖u‖ ≤ 1-δ →
      ‖deriv f z‖ ≤ C*‖deriv f u‖ := by
  refine ⟨16/δ^4,by positivity,?_⟩
  intro f z u h j a b
  have e : ‖z‖ < 1 := by linarith only [a,d]
  have k := Univalent.derivative_upper h j e
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr e) _)] at k
  have w := (Univalent.reverse_growth h j (show ‖u‖ < 1 by linarith only [b,d])).2
  have A : ‖deriv f z‖*δ^3 ≤ 2*‖deriv f 0‖ := by
    linarith only [k,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le
      (show δ ≤ 1-‖z‖ by linarith only [a]) 3) (norm_nonneg (deriv f z)),
      mul_le_mul_of_nonneg_left e.le (norm_nonneg (deriv f 0))]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [w,mul_le_mul_of_nonneg_left A d.le,
    mul_le_mul_of_nonneg_right b (norm_nonneg (deriv f 0))]

public theorem disk (d : 0 < δ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ {f : ℂ → ℂ} {z u : ℂ} {R : ℝ},
      AnalyticOnNhd ℂ f Renorm.disk → InjOn f Renorm.disk → 0 < R →
      ‖z‖ ≤ 1-δ → ‖u‖ ≤ 1-δ →
      R ≤ 64*‖deriv f u‖ → ‖deriv f u‖ ≤ 64*R →
      dist (f z) (f u) ≤ C*R ∧ ball (f z) (ε*R) ⊆ f '' Renorm.disk := by
  obtain ⟨C,p,W⟩ := transport d
  refine ⟨(128*C+128)/δ,δ/(256*C),by positivity,by positivity,?_⟩
  intro f z u R h j _ a b v w
  have q (x) (e : ‖x‖ ≤ 1-δ) :
      δ*dist (f 0) (f x) ≤ 2*‖deriv f x‖ := by
    rw [dist_eq_norm]
    linarith only [(Univalent.reverse_growth h j (show ‖x‖ < 1 by linarith only [e,d])).1,
      mul_le_mul_of_nonneg_right e (norm_nonneg (f 0-f x))]
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ d]
    linarith only [q z a,q u b,W h j a b,w,mul_le_mul_of_nonneg_left w p.le,
      mul_le_mul_of_nonneg_right (dist_triangle_left (f z) (f u) (f 0)) d.le]
  have N : ball z δ ⊆ Renorm.disk := ball_subset_ball' (by rw [dist_zero_right];linarith only [a])
  apply Subset.trans _ (image_mono N)
  apply Subset.trans _ (koebe_quarter' (h.mono N) (j.mono N))
  apply ball_subset_ball
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v d.le,mul_le_mul_of_nonneg_left (W h j b a) d.le]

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
