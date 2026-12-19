module

public import MandelbrotArea.SurgeryFlightPressureWitness
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Critical return values and derivatives in the normalized inverse chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures

@[expose] public def forward (c u v : ℂ) (n : ℕ) (z : ℂ) :=
  (quad c)^[n+1] (u*z)/(u*v)

public lemma speed (c w : ℂ) (n : ℕ) :
    mulAt c w (n+1) = mulAt c (quad c w) n * (2*w) := by
  have q := (state c (quad c w) n).2.comp w (quad_deriv c w)
  exact (state c w (n+1)).2.unique q

namespace Marker
variable (h : Marker c k n G p v K) (𝒮 : InfiniteReturns c)
include h

public lemma nonzero : v ≠ 0 := norm_pos_iff.mp (one_pos.trans_le h.scale)

public lemma maps_root (m : ‖y‖ < 1) (e : z^2 = G y) :
    (quad c)^[n+1] (critical k c*z) = critical k c*v*y := by
  rw [iterate_succ_apply,quad,mul_pow,e,add_comm]
  exact h.maps _ (mem_ball_zero_iff.mpr m)

public lemma velocity (m : ‖y‖ < 1) :
    mulAt c (c+critical k c^2*G y) n * (critical k c^2*deriv G y) = critical k c*v := by
  have w := mem_ball_zero_iff.mpr m
  have q := (state c (c+critical k c^2*G y) n).2.comp y
    ((((h.family.analytic y w).differentiableAt.hasDerivAt).const_mul (critical k c^2)).const_add c)
  have t := (hasDerivAt_id' y).const_mul (critical k c*v)
  have b := q.unique (t.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds w] with z m using h.maps z m))
  rwa [mul_one] at b

include 𝒮

public lemma forward_eq (m : ‖y‖ < 1) (e : z^2 = G y) :
    forward c (critical k c) v n z = y := by
  rw [forward,h.maps_root m e,mul_div_cancel_left₀ _ (mul_ne_zero (𝒮.no_center k) h.nonzero)]

public lemma chain (m : ‖y‖ < 1) (e : z^2 = G y) :
    deriv G y * mulAt c (critical k c*z) (n+1) = 2*z*v := by
  rw [speed,quad,mul_pow,e,add_comm]
  apply mul_left_cancel₀ (𝒮.no_center k)
  linear_combination (2*z) * h.velocity m

public lemma motion (m : ‖y‖ < 1) (e : z^2 = G y) (F : ℂ → ℂ) :
    Flight.deficit ((deriv G y)^2*zoom (critical k c) F z)
      (4*G y*v^2*zoom (critical k c) F (v*y)) =
      ‖deriv G y‖^2*loss c (critical k c) n F z := by
  rw [loss,← norm_pow,← Flight.homogeneous,h.maps_root m e]
  congr 1
  rw [zoom,← e,← mul_assoc,show 4*z^2*v^2=(2*z*v)^2 by ring,← h.chain 𝒮 m e,← mul_assoc (critical k c) v y]
  ring

end Marker

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
