module

public import MandelbrotArea.RimReturnPlaneRootCover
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
# Cancelling the final sheet after a deep first entry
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

/-- Cancel a terminal landing. The inverse of the whole orbit
selects the same final sheet as the given preimage. -/
public lemma strip (p : 0 < t) (N : 0 < n) (h : Lift c g 0 j (256*t))
    (b : Lift c f ((quad c)^[j] y) (j+n) (256*t))
    (w : ‖(quad c)^[j] y‖ < t) (q : g ((quad c)^[j] y) = y)
    (e : f ((quad c)^[j] y) = z) (a : (quad c)^[n] z = y) :
    ∀ r : ℝ, 0 < r → ball y r ⊆ g '' ball 0 t →
      ∃ G, Lift c G y n r ∧ G y = z := by
  have m := h.pos
  have F := b.suffix (j:=n) (by omega)
  rw [Nat.add_sub_cancel] at F
  have H := recenter (z:=(quad c)^[j] y) h (show 0 < 2*t by positivity)
    (by rw [dist_zero_right]; linarith)
  have C := Continuation.agree (by positivity : 0 < 2*t) le_rfl (by linarith : 2*t ≤ 256*t)
    H F (by rw [comp_apply,e,a,q])
  intro r R J
  refine ⟨f ∘ (quad c)^[j],⟨N,R,?_,?_⟩,e⟩
  · intro x l
    obtain ⟨u,v,rfl⟩ := J l
    refine (b.ana _ ?_).comp (((iterate_entire c j) _ (mem_univ _)))
    rw [h.inv _ (ball_subset_ball (by linarith : t ≤ 256*t) v),mem_ball]
    linarith only [w,mem_ball_zero_iff.mp v,norm_sub_le u ((quad c)^[j] y),
      dist_eq_norm u ((quad c)^[j] y),p]
  · intro x l
    obtain ⟨u,v,rfl⟩ := J l
    rw [comp_apply,h.inv _ (ball_subset_ball (by linarith : t ≤ 256*t) v)]
    refine (C (show u ∈ ball ((quad c)^[j] y) (2*t) from ?_)).symm
    rw [mem_ball,dist_eq_norm]
    linarith only [w,mem_ball_zero_iff.mp v,norm_sub_le u ((quad c)^[j] y)]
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
