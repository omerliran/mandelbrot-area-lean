module

public import MandelbrotArea.RimReturnGapPowerMatched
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
# Bounds on a compact disk of a marked inverse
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

namespace Contact
variable {N : ℕ} {l₁ : ℕ}

public structure Mark (f : ℂ → ℂ) (x : ℂ) (R : ℝ) : Prop where
  ana : AnalyticOnNhd ℂ f Renorm.disk
  inj : InjOn f Renorm.disk
  anchor : ∃ u, ‖u‖ ≤ 1/2 ∧ f u = x ∧
    R ≤ 64*‖deriv f u‖ ∧ ‖deriv f u‖ ≤ 64*R

namespace Mark
variable (A₀ : Mark f x R)
include A₀

public lemma center :
    dist (f 0) x ≤ 2048*R ∧ R ≤ 1024*‖deriv f 0‖ ∧ ‖deriv f 0‖ ≤ 1024*R := by
  obtain ⟨u,e,rfl,l,d⟩ := A₀.anchor
  have v := (Univalent.reverse_growth A₀.ana A₀.inj (show ‖u‖ < 1 by linarith only [e])).2
  obtain ⟨r,h⟩ := ContactsAtScale.half A₀.ana A₀.inj e
  have a : ‖deriv f 0‖ ≤ 1024*R := by
    linarith only [v,d,mul_le_mul_of_nonneg_right e (norm_nonneg (deriv f 0))]
  rw [dist_comm]
  exact ⟨by linarith only [a,h],by linarith only [l,r],a⟩

public lemma regular (d : 0 < δ) (w : z ∈ closedBall (0:ℂ) (1-δ)) :
    ‖deriv f z‖ ≤ (2048/δ^3)*R := by
  have u := mem_closedBall_zero_iff.mp w
  have e : ‖z‖ < 1 := by linarith only [u,d]
  have s := Univalent.derivative_upper A₀.ana A₀.inj e
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr e) _)] at s
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [s,A₀.center.2.2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.le
      (show δ ≤ 1-‖z‖ by linarith only [u]) 3) (norm_nonneg (deriv f z)),
    mul_le_mul_of_nonneg_left e.le (norm_nonneg (deriv f 0))]

public lemma lip (d : 0 < δ) (w : z ∈ closedBall (0:ℂ) (1-δ))
    (v : y ∈ closedBall (0:ℂ) (1-δ)) :
    dist (f z) (f y) ≤ (2048/δ^3)*R*dist z y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall (0:ℂ) (1-δ)).norm_image_sub_le_of_norm_deriv_le
    (fun u h ↦ (A₀.ana _ (closedBall_subset_ball (show 1-δ < 1 by linarith only [d]) h)).differentiableAt)
    (fun _ h ↦ A₀.regular d h) v w

public lemma image (d : 0 < δ) (q : 0 < R) (w : z ∈ closedBall (0:ℂ) (1-δ))
    (e : dist y (f z) ≤ δ^2/65536*R) : y ∈ f '' Renorm.disk := by
  have u := mem_closedBall_zero_iff.mp w
  have N : ball z δ ⊆ Renorm.disk := ball_subset_ball' (by rw [dist_zero_right];linarith only [u])
  apply image_mono N
  apply koebe_quarter' (A₀.ana.mono N) (A₀.inj.mono N)
  have g := (Univalent.reverse_growth A₀.ana A₀.inj
    (show ‖z‖ < 1 by linarith only [u,d])).2
  have h : δ*R ≤ 8192*‖deriv f z‖ := by
    linarith only [g,mul_le_mul_of_nonneg_left A₀.center.2.1 d.le,
      mul_le_mul_of_nonneg_right u (norm_nonneg (deriv f 0))]
  rw [mem_ball]
  linarith only [e,mul_le_mul_of_nonneg_left h d.le,mul_pos (sq_pos_of_pos d) q]

end Mark

end Contact

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
