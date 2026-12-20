module

public import MandelbrotArea.RimReturnPlaneOrderedScarcity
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
# A two-radius test on positions of the critical orbit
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
open Continuation

/-- Two simultaneous restrictions. Every point must eventually
visit again many times, but on any one excursion the visits near
the chosen position have zero relative frequency. -/
public theorem constrained (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i)) :
    ∃ S ⊆ residual (L:Filter ι) c κ₀, IsCompact S ∧ IsConnected S ∧ S.Nontrivial ∧
      ∃ E : Set ℂ, E.Countable ∧
        (∀ o ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r → ∀ M : ℕ,
          ∀ᶠ i in (L:Filter ι), frequent_disk c (critical (κ₀ i) c) o d M) ∧
        ∀ o ∈ S \ E, dilute (L:Filter ι) c κ₀ o := by
  have q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w ε e)] with i H
    simpa only [dist_zero_right,norm_norm] using H.1
  obtain ⟨S,j,k,f,n,Z⟩ := uniform_repetition L s h b t p w
  obtain ⟨θ,_,_,y,_,_,a⟩ := trial_focus L s b t p w
  exact ⟨S,j,k,f,n,_,exceptions_countable L s q,Z,
    fun o u ↦ scarcity L s b (by linarith only [t] : 1 ≤ T+1) y a.fine (j u.1) u.2⟩

/-- Return counts in two concentric disks on the actual critical orbit.
All indices in the excursion are required to avoid a fixed central disk. -/
@[expose] public def concentrated (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (o : ℂ) :=
  ∃ ε α : ℝ, 0 < ε ∧ 0 < α ∧ ∀ d : ℝ, 0 < d → d < ε →
    ∃ M : ℕ, ∃ᶠ i in l, let u := critical (κ₀ i) c
      ∃ j n : ℕ, Avoid c u (critical j c) n α ∧
        (hits c u o (critical j c) ε n).card <
          M * ((hits c u o (critical j c) d n).card - 1)

public lemma concentrated.excludes (j : concentrated l c κ₀ o) (m : dilute l c κ₀ o) : False := by
  obtain ⟨ε,α,x,y,g⟩ := j
  obtain ⟨d,p,q,r⟩ := m ε x α y
  obtain ⟨M,W⟩ := g d p q
  obtain ⟨_,⟨j,n,v,w⟩,t⟩ := (W.and_eventually (r M)).exists
  exact w.not_ge (t _ n v)

/-- An orbit test for coverage, using just the positions of the
critical orbit in addition to the original trials. -/
public theorem frequency_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i))
    (h : ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S → IsConnected S →
      S.Nontrivial → ¬{o ∈ S | concentrated (L:Filter ι) c κ₀ o}.Countable) :
    Ample c := by
  by_contra u
  obtain ⟨S,g,k,f,n,E,a,_,b⟩ := constrained L s u b t p w
  apply h S (g.trans sdiff_subset) k f n
  apply a.mono
  rintro o ⟨m,j⟩
  by_contra y
  exact j.excludes (b o ⟨m,y⟩)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
