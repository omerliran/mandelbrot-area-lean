module

public import MandelbrotArea.RimReturnPlaneRootReflect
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
# Uniformly small total cost on a central chart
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

/-- Total cost of cuts centered at zero, uniformly over all scales.
All shifted sheets omit the same reflected orbit up to the shortest
depth. Their centers cannot recur before reaching zero. -/
public theorem universal_total (a : 0 < δ) (p : 0 < K) (e : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c u : ℂ} {n i : ℕ} {R D : ℝ},
      c ∉ attracting → u ≠ 0 → 0 < R → R ≤ d*‖u‖ →
      Cuts c 0 u n (ball 0 R) δ K i D → D ≤ ε := by
  obtain ⟨A,_,H⟩ := universal_packing a (show 0 < ε/K by positivity)
  obtain ⟨d,d₀,L⟩ := earlier_general a A
  refine ⟨d,d₀,?_⟩
  rintro c u n i R D s h r t ⟨I,G,V,b,B⟩
  apply B.trans
  rw [← le_div_iff₀' p]
  rcases I.eq_empty_or_nonempty with rfl|m
  · simp only [Finset.sum_empty]
    positivity
  let M := I.max' m
  have y := (b M (I.max'_mem m)).2
  have C : IsPreconnected (G M '' Renorm.disk) :=
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected.image _ y.analytic.continuousOn
  have E : c ∈ G M '' Renorm.disk := ⟨_,mem_ball_zero_iff.mpr y.inside,y.mark⟩
  obtain ⟨j,J,x,Q,X⟩ := L (n:=n-M) s r t C E ⟨0,Charts.center_mem,rfl⟩ y.away
    (fun _ m ↦ y.image _ m)
  let U := ⋃ k ∈ I, G k '' Renorm.disk
  have Y (k) (w : k ∈ I) : G k '' Renorm.disk ⊆ U := subset_iUnion₂_of_subset k w Subset.rfl
  have O : IsOpen U := by
    refine isOpen_iUnion fun k ↦ isOpen_iUnion fun w ↦ ?_
    have z := (b k w).2.sheet
    exact (DiskMap.of_bij z.ana z.inj.bijOn_image).openImage _ isOpen_ball Subset.rfl
  have T : U ⊆ ball c (2+2*‖c‖+R) := by
    intro z W
    obtain ⟨k,w,q⟩ := mem_iUnion₂.mp W
    rw [mem_ball,dist_eq_norm]
    apply (norm_sub_le _ _).trans_lt
    by_cases g : 2+‖c‖ ≤ ‖z‖
    · have f := mem_ball_zero_iff.mp ((b k w).2.image _ q)
      linarith only [outside_orbit c g (n-k),f,norm_nonneg c,r]
    linarith only [g,r]
  have P : Reflects c (n-M) U := by
    intro z W j a
    obtain ⟨k,w,q⟩ := mem_iUnion₂.mp W
    exact reflected (b k w).2 _ q j (a.trans_le (Nat.sub_le_sub_left (I.le_max' _ w) n))
  have Z : Sequence c U I G V := by
    refine ⟨fun _ w ↦ (b _ w).2.analytic,fun k w z q ↦ Y k w ⟨z,q,rfl⟩,
      fun _ w ↦ (b _ w).2.inside,fun _ w ↦ (b _ w).2.mark,?_⟩
    intro k l j v g
    exact (b k l).2.omit (b j v).2 g (fun f ↦ f.2 0 (Nat.sub_pos_of_lt g) (by simp))
  exact H s (sq_pos_of_pos (norm_pos_iff.mpr h)) J Q X O (Y _ (I.max'_mem m) E)
    ⟨_,by positivity,T⟩ P Z (fun _ w ↦ (b _ w).2.away)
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
