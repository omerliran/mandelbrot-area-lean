module

public import MandelbrotArea.RimReturnPlaneDuoSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A recurrence obstruction to indefinitely repeating a close lag
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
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
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- Some iterate of the lag leaves a fixed neighborhood of the visit.
The starting post never has to be isolated. -/
public theorem escape (Ω : Source c k r R A B δ) (a : 1 ≤ T)
    (s : Revisit c k i j T η ε) :
    ∃ m : ℕ, η/(256*T*A) <
      dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) := by
  by_contra! h
  have y := one_pos.trans_le a
  have u := one_pos.trans_le Ω.norm
  have g := Ω.pos
  obtain ⟨n,l,v⟩ := frequently_atTop.mp
    (often Ω.returns (show 0 < r/(2*A) by positivity)) i
  let p := j-i
  have x : 0 < p := Nat.sub_pos_of_lt s.first
  let m := (n-i)/p
  let w := i+(n-i)%p
  have f : i ≤ w := Nat.le_add_right _ _
  have d : w ≤ k := by
    have := Nat.mod_lt (n-i) x
    have := s.last
    unfold w
    unfold p at *
    omega
  have b : w-i+(i+m*(j-i)) = n := by
    have H : (n-i)%p+m*p=n-i := by rw [mul_comm m]; exact Nat.mod_add_div _ _
    change w-i+(i+m*p) = n
    unfold w
    omega
  have e := relative_shift a Ω.norm (by norm_num : 0 < (1:ℝ)/16) (by norm_num)
    Ω f d s.strong s.bounded (i:=i+m*(j-i)) ((h m).trans (le_of_eq (by ring)))
  rw [b,Moment.point,Moment.point,scale_dist,Ω.final,norm_div,Ω.final,
    ← mul_div_assoc,div_le_div_iff_of_pos_right g] at e
  have L := dist_triangle (critical w c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right,dist_comm] at L
  have H : ‖critical w c‖ ≤ 2*‖critical n c‖ := by linarith only [e,L]
  rw [lt_div_iff₀ (by positivity : 0 < 2*A)] at v
  linarith only [Ω.earlier w d,mul_le_mul_of_nonneg_left H u.le,v]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
