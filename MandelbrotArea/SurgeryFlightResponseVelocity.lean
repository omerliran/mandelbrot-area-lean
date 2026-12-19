module

public import MandelbrotArea.SurgeryFlightResponsePulse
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
# The simple-pole profiles for relative logarithmic velocities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightResponse

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet Prefix Punctures
open Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open FlightPressure
open Pushforward (invDyn poles)
open scoped Classical

variable {D V₀ : Set ℂ} {F G H : ℂ → ℂ} {u p : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ} {b₁ : ℕ → ℂ}
variable {K d η μ ν ρ θ X T : ℝ}
variable {a₀ a₁ : ℂ}
open FlightWindow
variable {g₀ g₁ : ℕ → ℂ}

public theorem relative (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (w : 1 ≤ R) (N : ℕ) :
    Profile c k R (velocity c i-velocity c k)
      (N:=N) (fun j ↦ -2*(pulse c k i j.val-pulse c k k j.val))
      (lineCost c k i A R N) := by
  have p := one_pos.trans_le Ω.norm
  have q := one_pos.trans_le w
  have e := High.positive c k (N+1)
  have a := cost_pos p q N
  have f : 0 ≤ 66*π*(gauge c k i A+gauge c k k A) := by
    have t := one_pos.trans_le (gauge_pos Ω l)
    have u := one_pos.trans_le (gauge_pos Ω le_rfl)
    positivity
  refine ⟨_,(difference_budget Ω l).increase
    (le_add_of_nonneg_right (by positivity)),?_⟩
  intro z u
  let D := fun i ↦ zoom (critical k c) (Ratio.field c i) z + critical k c*velocity c i/z -
    poly (N:=N) (fun m ↦ -2*pulse c k i m.val) z
  have v : poly (N:=N) (fun j ↦ -2*(pulse c k i j.val-pulse c k k j.val)) z =
      poly (N:=N) (fun j ↦ -2*pulse c k i j.val) z -
      poly (N:=N) (fun j ↦ -2*pulse c k k j.val) z := by
    simp only [poly,mul_sub,sub_mul,Finset.sum_sub_distrib]
  have y :
      zoom (critical k c) (fun z ↦ Ratio.field c i z - Ratio.field c k z) z +
      critical k c*(velocity c i-velocity c k)/z -
      poly (N:=N) (fun j ↦ -2*(pulse c k i j.val-pulse c k k j.val)) z = D i-D k := by
    rw [v]
    unfold D zoom
    ring
  rw [y,lineCost]
  apply (norm_sub_le _ _).trans
  have A₁ : ‖D i‖ ≤ _ := line_fit Ω l w u N
  have A₂ : ‖D k‖ ≤ _ := line_fit Ω le_rfl w u N
  exact (add_le_add A₁ A₂).trans (by linarith only [f])

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
