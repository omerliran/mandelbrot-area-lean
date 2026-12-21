module

public import MandelbrotArea.RimReturnPlaneRootOmit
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
# Two omitted values at arbitrary scales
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

/-- No reference preimage at a comparable scale is needed. In the
absence of such a preimage, extract a branch across the empty annulus
and apply the two omissions after that iterate. -/
public theorem universal_squeeze (p : 0 < δ) (a : 0 < r) (m : r < t) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x : ℂ} {D : ℝ} {n i : ℕ} {f : ℂ → ℂ},
      c ∉ attracting → 0 < D → i < n → (quad c)^[i] x = 0 → A*dist x c < D →
      AnalyticOnNhd ℂ f (ball 0 t) → f 0 = c → Reflects c n (f '' ball 0 t) →
      MapsTo f (closedBall 0 r) (ball c (δ*D)) := by
  let β := min δ 1
  have y : 0 < β := lt_min p one_pos
  let L := 2*r/(t-r)
  have H : Punctures.Core 0 t r (t-r) L :=
    ⟨by linarith,by linarith,by unfold L; rw [mul_div_cancel₀ _ (by linarith)]⟩
  let B := max 32 (8*(Punctures.cost L 1+1)/β)
  have b : 32 ≤ B := le_max_left ..
  have J : 8*(Punctures.cost L 1+1) ≤ B*β := (div_le_iff₀ y).mp (le_max_right ..)
  obtain ⟨C,u,E⟩ := RootRing.extraction
  let T := C*B
  have t₀ : 1 ≤ T := one_le_mul_of_one_le_of_one_le u (by linarith only [b])
  have t₁ := one_pos.trans_le t₀
  obtain ⟨A,g,F⟩ := Ordered.squeeze p a m (by linarith only [t₀] : 1 ≤ 2*T)
    (by linarith only [t₀] : 0 < T+1)
  refine ⟨max A (2*T),g.trans (le_max_left ..),?_⟩
  intro c x D n i f s d j w o h e G
  have R : A*dist x c < D :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg).trans_lt o
  have v : dist x c < D := (le_mul_of_one_le_left dist_nonneg g).trans_lt R
  by_cases q : RootRing.GapAt c n T D
  · rcases E b d q with Q|⟨_,_,h₁⟩
    · exact ((le_mul_of_one_le_left d.le t₀).trans_lt (Q i j x w)).not_ge v.le |>.elim
    exact (collapse s h₁ y (min_le_right ..) a m H J h e G).mono_right
      (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left ..) d.le))
  unfold RootRing.GapAt at q
  push Not at q
  obtain ⟨l,l₀,z,Z,q₁,q₂⟩ := q
  have V : 2*T*dist x c < D :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg).trans_lt o
  have Y : D ≤ 2*T*dist x z := by
    linarith only [V,q₁,mul_le_mul_of_nonneg_left (dist_triangle_left z c x) t₁.le,
      mul_le_mul_of_nonneg_left (dist_comm z x).le t₁.le]
  have X : dist x z ≤ (T+1)*D := by
    linarith only [q₂,v,dist_triangle_right x z c]
  exact F d R Y X h e (fun u t E ↦ (G x ⟨u,t,E⟩ i j).1 w)
    (fun u t E ↦ (G z ⟨u,t,E⟩ l l₀).1 Z)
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
