module

public import MandelbrotArea.RimReturnGapPowerDiaCount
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
# Restricting a two-mark return disk around the orbit endpoint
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

public structure Window (c x : ℂ) (n m : ℕ) (R δ : ℝ) (g : ℂ → ℂ) : Prop where
  chart : Expansion.Pullback c x m R g
  zero : ‖x‖ ≤ (1-δ)*R
  endpt : dist (critical n c) x ≤ (1-δ)*R
  base : g (coord x R (critical n c)) = critical (n-m) c

public theorem restrict (d : 0 < δ) (s : InfiniteReturns c) (h : Window c x n m R δ g) :
    ∃ f, Expansion.Pullback c (critical n c) m (δ/2*‖critical n c‖) f ∧
      f 0 = critical (n-m) c ∧ ∀ i, Site c f m i → Marked c g m i (δ/2) := by
  let y := critical n c
  let r := δ/2*‖y‖
  have a : 0 < ‖y‖ := norm_pos_iff.mpr (s.no_center n)
  have b : 0 < r := mul_pos (half_pos d) a
  have p := h.chart.pos
  have e : dist y x ≤ (1-δ)*R := h.endpt
  have k : ‖y‖ ≤ 2*R := by
    linarith only [e,h.zero,dist_triangle y x 0,dist_zero_right x,dist_zero_right y,mul_pos d p]
  let φ := fun z ↦ coord x R (y+(r:ℂ)*z)
  have Z (z : ℂ) :
      R*‖φ z‖ ≤ dist y x+r*‖z‖ := by
    rw [show φ z = (y+(r:ℂ)*z-x)/(R:ℂ) by rfl,norm_div,Complex.norm_real,
      Real.norm_of_nonneg p.le,mul_div_cancel₀ _ p.ne',← dist_eq_norm]
    apply (dist_triangle _ y x).trans
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg b.le,add_comm]
  have L (z) (u : z ∈ Renorm.disk) : φ z ∈ Renorm.disk := by
    rw [Renorm.disk,mem_ball_zero_iff]
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [e,Z z,mul_lt_of_lt_one_right b (mem_ball_zero_iff.mp u),
      show r ≤ δ*R by unfold r;linarith only [mul_le_mul_of_nonneg_left k d.le]]
  refine ⟨g ∘ φ,⟨b,?_,?_⟩,?_,?_⟩
  · intro z u
    have Q : AnalyticAt ℂ φ z :=
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).sub analyticAt_const).div_const
    exact (h.chart.ana _ (L z u)).comp Q
  · intro z u
    rw [comp_apply,h.chart.solves _ (L z u),show φ z = (y+(r:ℂ)*z-x)/(R:ℂ) by rfl,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]
  · rw [comp_apply,show φ 0 = coord x R (critical n c) by simp [φ,y],h.base]
  rintro i ⟨l,z,q,o⟩
  refine ⟨l,φ z,?_,o⟩
  apply le_of_mul_le_mul_left _ p
  linarith only [e,Z z,mul_le_mul_of_nonneg_left q b.le,
    show r ≤ δ*R by unfold r;linarith only [mul_le_mul_of_nonneg_left k d.le]]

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
