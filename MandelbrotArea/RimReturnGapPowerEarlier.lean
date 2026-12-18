module

public import MandelbrotArea.RimReturnGapPowerBand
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
# A second encounter before the complementary time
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

namespace Record
variable (M : Record c x g k m n L R K T ρ)

public theorem earlier (M : Record c x g k m n L R K T ρ)
    (h : Exit c g m n i j K L) (Y : Band c n m i j β) :
    ∃ l < i-j, Carried c g m l ∧
      400*β^3*(dist (critical l c) (critical i c)+dist (critical j c) (critical i c)) ≤
        99*dist (critical j c) (critical i c) := by
  let e := dist (critical j c) (critical i c)
  let D := (99-400*β^3)*e/(400*β^3)
  have p := Y.pos
  have u := Y.cap
  have w : 0 < 99-400*β^3 := by linarith only [pow_le_pow_left₀ p.le u 3]
  have o : 0 < e := h.pos
  have b : 0 < D := by unfold D;positivity
  have d : 400*β^3*D = (99-400*β^3)*e := mul_div_cancel₀ _ (by positivity)
  have J : ¬Backward.Inverse c (critical i c) (critical (i-(i-j)) c) (i-j) D := by
    rw [Nat.sub_sub_self h.drop.le]
    intro F
    have U := travel (no_short M.returns _) h.drop.le F p (by linarith only [u])
    apply impossible p u M.positive o d Y.lower
    exact U.trans (mul_le_mul_of_nonneg_left Y.upper (by positivity))
  obtain ⟨l,a,f,v,E⟩ := ContactsAtScale.first b (Nat.sub_le _ _) J
  have P := E.interior
  have Z : D ≤ ρ*L^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < β^3 by positivity)
    have r : e ≤ K*‖dyn c n‖*L^2 := h.step
    linarith only [d,r,mul_le_mul_of_nonneg_right (M.small Y.long) (sq_nonneg L),
      show 0 ≤ β^3*e by positivity,o]
  refine ⟨l,a,M.carry h.inner E (P.le.trans Z),?_⟩
  change 400*β^3*(dist (critical l c) (critical i c)+e) ≤ 99*e
  linarith only [d,mul_le_mul_of_nonneg_left P.le (show 0 ≤ β^3 by positivity)]

public theorem exclude (M : Record c x g k m n L R K T ρ) (h : Exit c g m n i j K L) : False := by
  obtain ⟨β,Y⟩ := M.band h
  obtain ⟨l,b,z,H⟩ := M.earlier h Y
  have p := Y.pos
  have u := Y.cap
  have d := h.inner.early
  have q := h.drop
  have w : l ≤ i := by omega
  have r : (l:ℝ) ≤ β*n := by
    have a : (l:ℝ)+j ≤ n := by exact_mod_cast (show l+j ≤ n by omega)
    linarith only [a,Y.time]
  have g : β^3*dist (critical l c) (critical n c) ≤ 2*K*‖dyn c n‖*L^2 := by
    have t : β^3 ≤ 1 := by linarith only [pow_le_pow_left₀ p.le u 3]
    linarith only [H,h.step,h.inner.near,
      mul_le_mul_of_nonneg_left (dist_triangle (critical l c) (critical i c) (critical n c))
        (show 0 ≤ β^3 by positivity),
      mul_le_mul_of_nonneg_right t (dist_nonneg (x:=critical i c) (y:=critical n c)),
      mul_nonneg (show 0 ≤ β^3 by positivity) h.pos.le,h.pos]
  have A := M.ratio Y.long (w.trans d) z r g
  have V : β^3*‖dyn c l‖ ≤ 99/100*‖dyn c i‖ := by
    apply le_of_mul_le_mul_left _ h.pos
    linarith only [mul_le_mul_of_nonneg_left (travel_full (no_short M.returns _) w h.full)
      (show 0 ≤ β^3 by positivity),mul_le_mul_of_nonneg_right H (norm_nonneg (dyn c i))]
  linarith only [A,V,Y.upper,mul_le_mul_of_nonneg_right u M.positive.le,M.positive]

end Record

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
