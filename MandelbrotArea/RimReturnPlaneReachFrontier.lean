module

public import MandelbrotArea.RimReturnPlaneReachContact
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
# No point on a frontier in the analytic domain can reach bounded values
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
namespace Reach

/-- The frontier cannot be carried into the locally bounded region within
the shielded prefix. The time may depend on both the index and the point. -/
public theorem frontier_excluded (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (d : z ∈ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))
    (f : z ∈ frontier (regularSet (L:Filter ι) (forms c κ₀ Z₀))) :
    z ∉ reaches (L:Filter ι) c κ₀ (regularSet (L:Filter ι) (forms c κ₀ Z₀)) := by
  intro v
  let W := regularSet (L:Filter ι) (forms c κ₀ Z₀)
  let D := domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)
  obtain ⟨M,R,m,p,w⟩ := eventually_inside d
  have h := one_pos.trans_le m
  obtain ⟨r,y,H⟩ := Metric.isOpen_iff.mp (domain_open.inter (opened s)) z (And.intro d v)
  let O := ball z (min R r)
  have i : z ∈ O := mem_ball_self (lt_min p y)
  have e : O ⊆ D ∩ reaches (L:Filter ι) c κ₀ W :=
    (ball_subset_ball (min_le_right _ _)).trans H
  have u : (O ∩ W).Nonempty :=
    mem_closure_iff_nhds.mp f.1 O (isOpen_ball.mem_nhds i)
  have b : ¬ O ⊆ W := by
    rw [regularSet_open.frontier_eq] at f
    exact fun g ↦ f.2 (g i)
  obtain ⟨x,_,t,t₀,g,A⟩ := Exchange.interval (D:=O) (fun _ j ↦ a _ (e j).1)
    isOpen_ball (convex_ball _ _).isPreconnected u b
  have C := distances (κ₀:=κ₀) L s (initial s B) (fun _ _ ↦ Eventually.of_forall T.shield)
    (show 0 < (1/M)/8 by positivity) x M
  apply (Ioo_infinite t₀).not_finite
  refine C.subset ?_
  rintro ρ ⟨l,k⟩
  obtain ⟨y,j,y₀,y₁⟩ := A ρ l k
  have I := g (closedBall_subset_closedBall k.le (sphere_subset_closedBall j))
  have r₀ : ∀ᶠ n in (L:Filter ι), y ∈ patch c (κ₀ n) (1/(1/M)) := by
    rw [one_div_one_div]
    exact w.mono fun _ l ↦ l (ball_subset_ball (min_le_left _ _) I)
  have c₀ := obstruction L s T q a (e I).1 (by
    rw [regularSet_open.frontier_eq]; exact ⟨y₀,y₁⟩) (e I).2
  have d₀ := room r₀.exists.choose_spec
  exact ⟨y,(by linarith only [d₀.1,show 0 < 1/M by positivity]),by simpa only [one_div_one_div] using d₀.2.1,
    mem_sphere.mp j,short_contact L s q c₀ (by positivity) r₀⟩

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
