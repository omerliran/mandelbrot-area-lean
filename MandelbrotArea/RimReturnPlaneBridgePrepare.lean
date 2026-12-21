module

public import MandelbrotArea.RimReturnPlaneBridgeTrack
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
# Uniform clearance and cost estimates for successive inverse disks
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

/-- The estimates needed at every depth of a pullback. All of them
use the same test point, even after changing the disk coordinates. -/
public structure Ready (c x z : ℂ) (χ : ℂ → ℂ) (W : Set ℂ) (u : ℂ) (n : ℕ)
    (R τ ε δ : ℝ) : Prop where
  region : MapsTo χ Renorm.disk W
  half : 1/2 ≤ τ
  margin : τ < 1
  small : ε ≤ 1/4
  reach : ∀ {φ : ℂ → ℂ}, Pointed φ → 1 ≤ ‖deriv φ 0‖ + 2*ε →
    ∃ w : ℂ, ‖w‖ ≤ τ ∧ χ (φ w) = x
  separate : ∀ {i : ℕ} {φ g : ℂ → ℂ}, i < n → Track c χ R i φ g →
    g 0 = (quad c)^[n-i] z → c ∈ g '' Renorm.disk →
    ∀ w : ℂ, ‖w‖ ≤ τ → δ*‖u‖^2 < dist (g w) c
  total : ∀ {i : ℕ} {D : ℝ},
    Cuts c x u n W δ ((8/(1-τ))^2) i D → D ≤ ε
  positive : 0 < δ

public lemma compact_separation (a : 0 < α) (p : 1/2 ≤ τ) (l : τ < 1) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ {c z : ℂ} {k n i : ℕ} {R : ℝ} {W : Set ℂ}
      {χ φ g : ℂ → ℂ}, 0 ∉ W → MapsTo χ Renorm.disk W →
      (∀ j : ℕ, critical j c ∈ W → After c k A j) →
      Avoid c (critical k c) z n α → i < n → Track c χ R i φ g →
      g 0 = (quad c)^[n-i] z → c ∈ g '' Renorm.disk →
      ∀ w : ℂ, ‖w‖ ≤ τ → δ*‖critical k c‖^2 < dist (g w) c := by
  obtain ⟨δ,A,v,u,F⟩ := shifted_away a p l
  refine ⟨δ,A,v,u,?_⟩
  intro c z k n i R W χ φ g m b j v₀ q t f r w y
  obtain ⟨s,_,o,Y,H,L⟩ := j i (by rw [critical_eq]; exact t.over b r)
  apply F t.branch.source _ (fun h ↦ t.clear b m h o H) L y
  rw [f,show n-i=n-(i+1)+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (v₀ _ (by omega)) _

public theorem prepare (b : 1 ≤ B) (a : 0 < α) (p : 0 < r) (l : r < 1) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x z : ℂ} {k n : ℕ} {R : ℝ} {W : Set ℂ} {χ : ℂ → ℂ},
      InfiniteReturns c → Shielded c k B → 0 < R → W ⊆ ball 0 R →
      0 ∉ W → MapsTo χ Renorm.disk W → x ∈ χ '' ball 0 r →
      (∀ j : ℕ, critical j c ∈ W → After c k A j) →
      (visits c x W n).card ≤ N → Avoid c (critical k c) z n α →
      ∃ τ ε δ : ℝ, Ready c x z χ W (critical k c) n R τ ε δ := by
  obtain ⟨t,ε,_,q,e,d,Y⟩ := compact_cover p l
  let τ := max (1/2) t
  have u : 1/2 ≤ τ := le_max_left ..
  have o : τ < 1 := max_lt (by norm_num) q
  obtain ⟨δ,A,v,_,F⟩ := compact_separation a u o
  obtain ⟨K,H,Z⟩ := total_cuts b v e
    (by have := sub_pos.mpr o; positivity : 0 < (8/(1-τ))^2) N
  refine ⟨max A K,H.trans (le_max_right ..),?_⟩
  rintro c x z k n R W χ s L P Q m j ⟨w,I,rfl⟩ G D U
  refine ⟨τ,ε,δ,j,u,o,d,?_,F m j (fun i h ↦ threshold (G i h) (le_max_left ..)) U,
    fun H ↦ Z s L P Q
      (prior_of_after m (fun i h ↦ threshold (G i h) (le_max_right ..))) D H,v⟩
  intro φ h m
  obtain ⟨z,f,g⟩ := Y h m I
  exact ⟨z,(mem_ball_zero_iff.mp f).le.trans (le_max_right ..),congrArg χ g⟩

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
