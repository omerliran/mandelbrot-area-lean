module

public import MandelbrotArea.RimReturnPlaneFlightWindows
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
# Coverage by isolating the initial punctures and infinity in a single region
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
public lemma initial_countable (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B) :
    (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))ᶜ.Countable := by
  obtain ⟨j,v⟩ := h.exists
  let f := fun i ↦ if Shielded c (κ₀ i) B then κ₀ i else κ₀ j
  have u (i) : Shielded c (f i) B := by
    unfold f
    split
    · assumption
    exact v
  apply (Punctured.Branch.all_posts L s b u).mono
  apply compl_subset_compl.mpr
  rintro z ⟨r,p,e⟩
  refine ⟨r,p,?_⟩
  filter_upwards [h,e] with i w a
  simpa only [f,ite_eq_left w] using a

/-- The checked family of neighborhoods can ignore every limiting post accumulated
after the shielded prefix, except for keeping the connecting region clear. -/
public theorem shells_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R)
    (g : Shells O (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i)) : Ample c := by
  have H := initial_countable L s b
    (Ultrafilter.frequently_iff_eventually.mp ((w _ one_pos).mono fun _ v ↦ v.2.1))
  have o : (0:ℂ) ∉ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1) := by
    rintro ⟨r,l,i⟩
    exact l.not_ge (by simpa using i.exists.choose_spec.1)
  obtain ⟨x,m⟩ := g.connected.1
  obtain ⟨M,r,a,d,V⟩ := eventually_inside (g.inside m)
  apply trial_coverage s b t p (g.access m domain_open H o post_closed j a c) (N:=N)
  intro ε e
  obtain ⟨i,i₀,q,u,v⟩ := ((w _ e).and_eventually ((near_eventually L c κ₀ e).and
    ((initial_eventually (L:Filter ι) c κ₀ e).and V))).exists
  exact ⟨κ₀ i,⟨q,u,v (mem_ball_self d)⟩,i₀⟩

public theorem interior_shells {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (g : Shells O (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i)) : Ample c := by
  obtain ⟨d,J,y,F⟩ := InteriorTrial.reduce u s b t e p
  exact shells_coverage (N:=J) L s b t y g j fun ε z ↦ (w _ z).mono (fun _ ↦ F)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
