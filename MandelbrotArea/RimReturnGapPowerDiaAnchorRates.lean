module

public import MandelbrotArea.RimReturnGapPowerDiaRates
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
# Uniform bounds for the inverse depths in a shielded disk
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

public lemma Field.bound (h : Field c k T R δ) (w : Window c 0 n m R δ g) :
    ‖critical n c‖ ≤ 2*T*‖critical k c‖ := by
  have y := w.endpt
  rw [dist_zero_right] at y
  linarith only [y,h.upper,mul_pos h.margin h.pos]

public lemma Book.anchor_rates (h : Book c k T R δ θ N)
    (X : Base c k (α*‖critical k c‖)) (a : 0 < α) (t : 0 < T)
    (b : m ∈ anchors c k R δ) :
    θ/(4*T) ≤ ‖dyn c m‖*‖critical k c‖ ∧
    ‖dyn c m‖*‖critical k c‖ ≤ 32*T/α^2 := by
  have y := h.strong m b
  obtain ⟨l,g,V⟩ := mem_anchors.mp b
  have e := h.field.bound V
  have p := pos_of_mul_pos_right X.pos a.le
  have J := X.clear.slope l
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at y
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor
  · linarith only [y,mul_le_mul_of_nonneg_right e (norm_nonneg (dyn c m))]
  apply le_of_mul_le_mul_right _ p
  linarith only [e,J]

public structure ReturnPair (c : ℂ) (k i l : ℕ) (A : ℝ) : Prop where
  close : ‖critical l c‖^2 ≤ A*‖critical k c‖^2
  back : ‖dyn c (l+1)‖ ≤ A*‖dyn c (i+1)‖
  forward : ‖dyn c (i+1)‖ ≤ A*‖dyn c (l+1)‖

public lemma reflected (p : 0 < ‖critical k c‖) (a : 0 < α) (g : 0 < γ) (u : 0 < C)
    (t : 0 < T) (r : α*‖critical k c‖ ≤ ‖critical i c‖)
    (b : ‖critical i c‖ ≤ 2*T*‖critical k c‖) (v : R ≤ 2*T*‖critical k c‖)
    (d : γ ≤ ‖dyn c m‖*‖critical k c‖) (e : ‖dyn c m‖*‖critical k c‖ ≤ D)
    (j : i-m = l+1)
    (h : ‖dyn c m‖*‖dyn c (i-m)‖ ≤ C*‖dyn c i‖ ∧
      ‖dyn c i‖ ≤ C*‖dyn c m‖*‖dyn c (i-m)‖ ∧
      dist (critical (i-m) c) c*‖dyn c m‖ ≤ 2*C*R)
    (w : 4*C*T/γ ≤ A) (q : C/(2*α*γ) ≤ A) (z : 4*C*T*D ≤ A) :
    ReturnPair c k i l A := by
  rw [j,square_distance] at h
  obtain ⟨x,y,H⟩ := h
  have U : ‖dyn c (i+1)‖ = 2*‖critical i c‖*‖dyn c i‖ := by
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ g
    linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg ‖critical l c‖),
      mul_le_mul_of_nonneg_right H p.le,mul_le_mul_of_nonneg_right v (mul_pos u p).le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ g).mp w) (sq_nonneg ‖critical k c‖)]
  · rw [U]
    apply le_of_mul_le_mul_right _ (show 0 < 2*α*γ by positivity)
    linarith only [mul_le_mul_of_nonneg_right d (show 0 ≤ α*‖dyn c (l+1)‖ by positivity),
      mul_le_mul_of_nonneg_right x (mul_pos a p).le,
      mul_le_mul_of_nonneg_right r (show 0 ≤ C*‖dyn c i‖ by positivity),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp q)
        (show 0 ≤ ‖critical i c‖*‖dyn c i‖ by positivity)]
  rw [U]
  linarith only [mul_le_mul_of_nonneg_right b (norm_nonneg (dyn c i)),
    mul_le_mul_of_nonneg_right y (mul_pos t p).le,
    mul_le_mul_of_nonneg_right e (show 0 ≤ C*T*‖dyn c (l+1)‖ by positivity),
    mul_le_mul_of_nonneg_right z (norm_nonneg (dyn c (l+1)))]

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
