module

public import MandelbrotArea.RimReturnPlaneFlightCompact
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
# Finiteness of the possible fixed points in an interior disk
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
variable {eligible : ℂ → ℝ → ℕ → Prop} {allowed : ℕ → ℕ → Prop}

public lemma separate_limits [l.NeBot] (s : Separated c eligible allowed)
    (h : ∀ᶠ i in l, eligible o d (κ₀ i)) (p : 0 < d) (w : d ≤ ‖o‖) (r : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G H : ℂ → ℂ}, Seen l c κ₀ allowed o d K G →
      Seen l c κ₀ allowed o d K H → Close G H ε → EqOn G H (closedBall 0 (1/2)) := by
  obtain ⟨ε,y,A⟩ := s.apart r p w
  refine ⟨ε/2,half_pos y,?_⟩
  intro G H g a j z t
  by_contra n₀
  have E := dist_pos.mpr n₀
  let η := min (ε/4) (dist (G z) (H z)/4)
  have i : 0 < η := by unfold η; positivity
  obtain ⟨l₀,H₀,⟨n,_,u,U,u₀,u₁,u₂⟩,m,_,v,V,v₀,v₁,v₂⟩ :=
    (h.and ((g.2 η i).and (a.2 η i))).exists
  have c₀ := (u₂.symm.trans (j.trans v₂)).increase
    (show η + (ε/2+η) ≤ ε by linarith only [show η ≤ ε/4 from min_le_left _ _])
  have R := (A H₀ u v u₀ v₀ u₁ v₁ c₀).2 t
  have D := u₂ z (mem_closedBall_zero_iff.mp t)
  rw [R] at D
  linarith only [show η ≤ dist (G z) (H z)/4 from min_le_right _ _,D,E,
    v₂ z (mem_closedBall_zero_iff.mp t),dist_triangle_right (G z) (H z) (V z)]

@[expose] public def fixedSet (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (allowed : ℕ → ℕ → Prop) (o : ℂ) (d K : ℝ) :=
  {z ∈ closedBall (0:ℂ) (1/2) | ∃ G, Seen l c κ₀ allowed o d K G ∧ G z = Target o d z}

public theorem finite [l.NeBot] (s : Separated c eligible allowed)
    (h : ∀ᶠ i in l, eligible o d (κ₀ i)) (p : 0 < d) (w : d ≤ ‖o‖)
    (a : ‖o‖ ≤ K) (e : 1 ≤ K*d) :
    (fixedSet l c κ₀ allowed o d K).Finite := by
  let S := fixedSet l c κ₀ allowed o d K
  by_contra! f
  have : Infinite S := infinite_coe_iff.mpr f
  let L := Ultrafilter.of (cofinite:Filter S)
  let Z : S → ℂ := Subtype.val
  choose Y g j using fun x : S ↦ x.property.2
  have q := fun x ↦ (g x).1
  obtain ⟨G,HG,_,U⟩ := family_limit L q
  obtain ⟨ε,b,V⟩ := separate_limits s h p w HG.pos
  obtain ⟨x,u⟩ := (U _ (half_pos b)).exists
  have D : ∀ᶠ y in (L:Filter S), Y x (Z y) = Target o d (Z y) := by
    filter_upwards [U _ (half_pos b)] with y v
    have C := V (g x) (g y) ((u.symm.trans v).increase (by linarith))
    exact (C y.property.1).trans (j y)
  have F : closedBall (0:ℂ) (1/2) ∈ L.map Z :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun y ↦ y.property.1)
  obtain ⟨z,z₀,z₁⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ F
  rw [Ultrafilter.coe_map] at z₁
  have W : Tendsto Z (L:Filter S) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨z₁,?_⟩
    by_cases m : z ∈ S
    · exact ((eventually_cofinite_ne (⟨z,m⟩:S)).filter_mono
        (Ultrafilter.of_le _)).mono (fun _ l t ↦ l (Subtype.ext t))
    exact Eventually.of_forall fun y t ↦ m ((show Z y = z from t) ▸ y.property)
  apply no_identity s h p w a e (g x)
  exact (q x).analytic.eqOn_of_preconnected_of_frequently_eq
    ((target_analytic o d).mono (subset_univ _)) (convex_ball _ _).isPreconnected
    (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) z₀) (W.frequently D.frequently)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
