module

public import MandelbrotArea.RimReturnPlaneDeliveryLanded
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
# Every point with a uniform first hit inherits regularity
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- A point that can reach the regular region in the prefix, uniformly
on a neighborhood, is itself regular. No boundary hypothesis is needed. -/
public theorem pull (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (Reach.clear (L:Filter ι) c κ₀)) :
    reaches (L:Filter ι) c κ₀ (regularSet (L:Filter ι) (forms c κ₀ Z₀)) ∩
      Reach.clear (L:Filter ι) c κ₀ ⊆ regularSet (L:Filter ι) (forms c κ₀ Z₀) := by
  rintro x ⟨v,i⟩
  let W := regularSet (L:Filter ι) (forms c κ₀ Z₀)
  obtain ⟨r,p,h⟩ := a x i
  unfold Reach.clear at i
  obtain ⟨M,R,m,o,A⟩ := Punctured.eventually_inside i
  have e := one_pos.trans_le m
  obtain ⟨d,b,H⟩ := Metric.isOpen_iff.mp (domain_open.inter (Reach.opened s)) x (And.intro i v)
  have C := distances (κ₀:=κ₀) L s (initial s B) (fun _ _ ↦ Eventually.of_forall T.shield)
    (show 0 < (1/M)/8 by positivity) x M
  by_contra n
  apply (Ioo_infinite (lt_min p (lt_min o b))).not_finite
  refine C.subset ?_
  rintro ρ ⟨l,k⟩
  obtain ⟨t,u⟩ := lt_min_iff.mp k
  obtain ⟨g,j⟩ := lt_min_iff.mp u
  have D : ¬sphere x ρ ⊆ W := fun f ↦ n (Exchange.fill (h.mono fun _ v ↦ v.mono
    (closedBall_subset_closedBall t.le)) l f)
  obtain ⟨y,z,Z⟩ := not_subset.mp D
  obtain ⟨i',S,V₀,V₁,R₀,j₀,Y⟩ := H (sphere_subset_ball j z)
  obtain ⟨r',b',Q⟩ := a y i'
  have f : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ᶠ v in (L:Filter ι), ¬Short c (κ₀ v) y t := by
    refine ⟨R₀,j₀,fun t e d ↦ Ultrafilter.eventually_not.mpr ?_⟩
    exact fun m ↦ Z (landed L s T q b' Q V₁ V₀ Y e d m)
  have J : ∀ᶠ n in (L:Filter ι), y ∈ patch c (κ₀ n) (1/(1/M)) := by
    rw [one_div_one_div]
    exact A.mono fun _ l ↦ l (sphere_subset_ball g z)
  obtain ⟨i₀,j₁⟩ := J.exists
  have d₀ := room j₁
  have h₁ := d₀.2.1
  rw [one_div_one_div] at h₁
  exact ⟨y,(by linarith only [d₀.1,show 0 < 1/M by positivity]),h₁,
    mem_sphere.mp z,short_contact L s q f (by positivity) J⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
