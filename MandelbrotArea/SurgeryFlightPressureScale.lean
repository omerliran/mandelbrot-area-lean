module

public import MandelbrotArea.SurgeryFlightPressurePassage
public import MandelbrotArea.RimReturnGapDebitEarlier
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
# Transport deficit at the terminal normalization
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

@[expose] public def zoom (u : ℂ) (F : ℂ → ℂ) (z : ℂ) :=
  u^2*F (u*z)

@[expose] public def loss (c u : ℂ) (n : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  Flight.deficit (zoom u F z)
    (u^2*((mulAt c (u*z) (n+1))^2*F ((quad c)^[n+1] (u*z))))

public lemma rescale (c u w : ℂ) (n : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    loss c (w*u) n F z = ‖w‖^2*loss c u n F (w*z) := by
  unfold loss zoom
  rw [mul_pow,show w*u*z = u*(w*z) by ring,mul_assoc (w^2) (u^2),
    mul_assoc (w^2) (u^2),Flight.homogeneous,norm_pow]

public lemma change (h : 0 < ‖w‖) (a : ‖w‖ ≤ A) (k : 1 ≤ K*‖w‖)
    (t : 0 < K) (d : 0 < η) (m : η ≤ ‖x‖) (u : ‖x‖+η ≤ ρ/A) :
    η/K ≤ ‖w*x‖ ∧ ‖w*x‖+η/K ≤ ρ := by
  have p := h.trans_le a
  have f : η/K ≤ ‖w‖*η := by
    rw [div_le_iff₀ t]
    linarith only [mul_le_mul_of_nonneg_right k d.le]
  rw [norm_mul]
  constructor
  · exact f.trans (mul_le_mul_of_nonneg_left m h.le)
  linarith only [f,(le_div_iff₀ p).mp u,
    mul_le_mul_of_nonneg_right a (add_nonneg (norm_nonneg x) d.le)]

public lemma shift (d : 0 < η) (h : 0 < ‖w‖) (k : 1 ≤ K*‖w‖)
    (t : 0 < K) (m : z ∈ ball (w*x) (η/K)) :
    z/w ∈ ball x η := by
  rw [mem_ball,dist_eq_norm,div_sub' (norm_pos_iff.mp h),norm_div,div_lt_iff₀ h]
  rw [mem_ball,dist_eq_norm,lt_div_iff₀ t] at m
  apply lt_of_mul_lt_mul_right _ t.le
  linarith only [m,mul_le_mul_of_nonneg_left k d.le]

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
