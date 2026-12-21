module

public import MandelbrotArea.RimReturnPlaneRootStrip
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
# A linear derivative cost at every precritical point with clearance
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- At any precritical point with clearance the inverse radius
loses just one power of its derivative. Neither the point nor the
prefix requires shielding or a bound on its duration. -/
public theorem linear :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x z : ℂ} {j n : ℕ} {R r : ℝ},
      NoShort c (j+n) → 0 < R → 0 < j → 0 < n →
      (quad c)^[j] x = 0 → Backward.Clear c x j R → Backward.Clear c z n R →
      0 < r → ‖mulAt c x j‖*r ≤ δ*R → (quad c)^[n] z ∈ closedBall x r →
      ∃ G, Lift c G ((quad c)^[n] z) n (250*r) ∧ G ((quad c)^[n] z) = z := by
  obtain ⟨d,p,_,H⟩ := deep
  refine ⟨d/1024,by positivity,?_⟩
  intro c x z j n R r s q m l E a b r₀ t w
  have v := mul_pos p q
  obtain ⟨g,h,e⟩ := H (z:=x) (s.weaken (Nat.le_add_right j n)) q m
    (fun i u ↦ (half_le_self q.le).trans (a i u)) (by rw [E,norm_zero]; exact v.le)
  rw [E] at h e
  let y := (quad c)^[n] z
  have Y : dist y x ≤ r := mem_closedBall.mp w
  have D (u : ℂ) (f : dist u x ≤ 251*r) : 4*‖mulAt c x j‖*dist u x < d*R := by
    linarith only [t,v,mul_le_mul_of_nonneg_left f (norm_nonneg (mulAt c x j))]
  obtain ⟨u,f,U⟩ := near_zero h e v a (D y (by linarith only [Y,r₀]))
  have J : Backward.Clear c z (j+n) (R/2) := by
    intro i k
    rcases lt_or_ge i n with v|v
    · exact (half_le_self q.le).trans (b i v)
    have F := U (i-n) (by omega)
    unfold y at F
    rwa [← iterate_add_apply,Nat.sub_add_cancel v] at F
  have Q : ‖(quad c)^[j+n] z‖ ≤ d*R := by rw [iterate_add_apply]; exact u.le
  obtain ⟨G,V,Z⟩ := H s q (by omega) J Q
  rw [iterate_add_apply] at V Z
  apply strip v l h V u f Z rfl _ (by positivity)
  intro i L
  apply (cover_disk h e (by linarith : d*R ≤ 256*(d*R))).2 i
  apply D i
  exact (dist_triangle i y x).trans (by linarith only [Y,show dist i y < 250*r from mem_ball.mp L])
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
