module

public import MandelbrotArea.RimReturnPlaneDuoClusters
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
# Two successive clusters with no assumption on parameter derivatives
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

public theorem shells_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R)
    (g : Shells O (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Two c B T R N ε (κ₀ i)) : Ample c := by
  have H := initial_countable L s b
    (Ultrafilter.frequently_iff_eventually.mp ((w _ one_pos).mono fun _ v ↦ v.2.1))
  have o : (0:ℂ) ∉ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1) := by
    rintro ⟨r,l,i⟩
    exact l.not_ge (by simpa using i.exists.choose_spec.1)
  obtain ⟨x,m⟩ := g.connected.1
  obtain ⟨M,r,a,d,V⟩ := eventually_inside (g.inside m)
  apply Duo.coverage s b t p (g.access m domain_open H o post_closed j a c) (N:=N)
  intro ε e
  obtain ⟨i,i₀,q,u,v⟩ := ((w _ e).and_eventually ((near_eventually L c κ₀ e).and
    ((initial_eventually (L:Filter ι) c κ₀ e).and V))).exists
  exact ⟨κ₀ i,⟨q,u,v (mem_ball_self d)⟩,i₀⟩

public theorem disconnected_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R) (h : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Two c B T R N ε (κ₀ i)) : Ample c := by
  apply Duo.coverage s b t p (near_access c 1 post_closed h) (N:=N)
  intro ε v
  obtain ⟨i,a,j⟩ := ((w _ v).and_eventually (near_eventually L c κ₀ v)).exists
  exact ⟨κ₀ i,j,a⟩


public theorem omits_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R) (h : Omits (L:Filter ι) c κ₀)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Two c B T R N ε (κ₀ i)) : Ample c := by
  obtain ⟨Q,g,H⟩ := Duration.select L s h
  apply Duo.coverage s b t p g.access (N:=N)
  intro ε v
  obtain ⟨i,a,j⟩ := ((w _ v).and_eventually (H _ v)).exists
  exact ⟨κ₀ i,j,a⟩

/-- A strong interior representative in each cluster suffices, without a visit count. -/
@[expose] public def Marked (c : ℂ) (B T R η : ℝ) (u : ℕ) (ε : ℝ) (k : ℕ) :=
  ‖critical k c‖ < ε ∧ Shielded c k B ∧
    ∃ i j n m a b : ℕ, Hit c k i j (Moment.point c k a) T ε ∧
      Hit c k n m (Moment.point c k b) T ε ∧
      (∀ l ∈ visits c k m (Moment.point c k b) R, j ≤ l) ∧
      (u+1)*(a+1) ≤ u*(k+1) ∧ (u+1)*(b+1) ≤ u*(k+1) ∧
      η ≤ ‖dyn c (a+1)‖ ∧ η ≤ ‖dyn c (b+1)‖

public theorem Marked.reduce (u : ℕ) (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (p : 0 < R) :
    ∃ d : ℝ, ∃ J : ℕ, 0 < d ∧ ∀ {ε : ℝ} {k : ℕ},
      Marked c B T R η u ε k → Two c B T d J ε k := by
  obtain ⟨a,θ,J,y,_,H⟩ := local_count b t e u
  refine ⟨min R a,J+J,lt_min p y,?_⟩
  rintro ε k ⟨r,W,i,j,n,m,l,v,o,f,h,I,D,F,G⟩
  have L := (H s W o.last (FlightInterior.Interior.of_mul I) F o.size).1
  have U := (H s W f.last (FlightInterior.Interior.of_mul D) G f.size).1
  refine ⟨r,W,i,j,n,m,_,_,o,f,fun _ z ↦ h _ (smaller (min_le_left _ _) z),?_⟩
  exact Nat.add_le_add ((Finset.card_le_card (smaller (min_le_right _ _))).trans L)
    ((Finset.card_le_card (smaller (min_le_right _ _))).trans U)

public theorem marked_shells {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (g : Shells O (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Marked c B T R η u ε (κ₀ i)) : Ample c := by
  obtain ⟨d,J,y,F⟩ := Marked.reduce u s b t e p
  exact Duo.shells_coverage (N:=J) L s b t y g j fun ε z ↦ (w _ z).mono (fun _ ↦ F)

public theorem marked_disconnected {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (h : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Marked c B T R η u ε (κ₀ i)) : Ample c := by
  obtain ⟨d,J,y,F⟩ := Marked.reduce u s b t e p
  exact Duo.disconnected_coverage (N:=J) L s b t y h fun ε z ↦ (w _ z).mono (fun _ ↦ F)

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
