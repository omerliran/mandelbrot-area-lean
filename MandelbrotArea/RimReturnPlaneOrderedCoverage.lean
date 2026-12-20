module

public import MandelbrotArea.RimReturnPlaneOrderedBand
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
# Coverage from bounded counts in a fixed derivative band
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
/-- Count visits using only positions and derivatives of orbit segments.
The full orbit can visit the neighborhood arbitrarily often outside this band. -/
@[expose] public def limited (c u o : ℂ) (R α : ℝ) (N : ℕ) :=
  ∀ z : ℂ, ∀ n : ℕ, 0 < n →
    z ∈ closedBall (u*o) (‖u‖*R) →
    (quad c)^[n] z ∈ closedBall (u*o) (‖u‖*R) →
    Continuation.Avoid c u z n α →
    ∀ I : Finset ℕ, (∀ i ∈ I, 0 < i ∧ i < n ∧
      dist ((quad c)^[i] z) ((quad c)^[n] z) < ‖u‖*R ∧
      ‖deriv ((quad c)^[n-i]) ((quad c)^[i] z)‖ ∈ Ioo (1/24) 4) →
    I.card ≤ N

public lemma unlimited (s : InfiniteReturns c) (v : u ≠ 0)
    (m : many c u o R α (N+1)) : ¬limited c u o R α N := by
  obtain ⟨z,y,n,r,p,t,a,b,h,rfl,d,_,I,j,l,w⟩ := m
  intro C
  have k := mul_pos (norm_pos_iff.mpr v) p
  suffices I.card ≤ N by omega
  apply C z n h a b d
  intro i q
  obtain ⟨i₀,i₁,i₂⟩ := Finset.mem_filter.mp (j q)
  obtain ⟨U,g,Y,J⟩ := w i q
  have H := mem_ball.mp i₂
  refine ⟨i₁,Finset.mem_range.mp i₀,?_,?_,U⟩
  · linarith only [H,k,mul_le_mul_of_nonneg_left t (norm_nonneg u)]
  rw [← J] at H U ⊢
  exact (derivative_band s k Y H.le U).1

/-- A single place on each continuum with bounded counts suffices.
There is no separate hypothesis of analytic continuation. -/
public theorem coverage {u₀ : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i))
    (h : ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S → IsConnected S →
      S.Nontrivial → ∃ x ∈ S, ∃ d : ℝ, 0 < d ∧ ∀ α : ℝ, 0 < α →
        ∃ N : ℕ, ∃ᶠ i in (L:Filter ι), limited c (critical (κ₀ i) c) x d α N) :
    Ample c := by
  by_contra v
  obtain ⟨S,a,k,f,n,H⟩ := continuum_trails L s v b t e p w
  obtain ⟨x,j,d,u,m⟩ := h S a k f n
  obtain ⟨α,y,Y⟩ := H d u
  obtain ⟨N,z⟩ := m α y
  obtain ⟨i,i₁,i₂⟩ := (z.and_eventually (Y (N+1))).exists
  exact unlimited s (s.no_center _) (i₂ x j) i₁

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
