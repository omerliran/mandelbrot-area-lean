module

public import MandelbrotArea.RimReturnPlaneFlightInterval
public import MandelbrotArea.RimReturnPlaneFlightCoverage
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
# One return circle works for all durations and for every reference set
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
variable {S₀ : ℝ → ℕ → Prop}

@[expose] public def EventuallyGaps (c : ℂ) (S₀ : ℝ → ℕ → Prop) (Γ : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ r : ℝ, 0 < r ∧
    ∀ k : ℕ, S₀ r k → GapAt c k t (Γ t)

public theorem gradual (s : InfiniteReturns c) (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (V₁ : ∀ {v w : ℝ} {k : ℕ}, v ≤ w → S₀ v k → S₀ w k)
    (E : EventuallyGaps c S₀ Γ) (p : 0 < δ) (w : δ ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k : ℕ} {x : ℂ}, S₀ r k →
      closedBall x δ ⊆ patch c k (1/δ) → ∃ b ∈ Icc (δ/2) δ,
      ∀ z ∈ sphere x b, Good c k (fun _ _ ↦ True) z r := by
  obtain ⟨d,d₀,I⟩ := interval g p w
  by_contra! V
  let a := fun n : ℕ ↦ (1:ℝ)/(n+1:ℝ)
  have y (n : ℕ) : 0 < a n := by unfold a; positivity
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have A : Tendsto a (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  obtain ⟨R,e,F⟩ := E (δ/8) (by positivity) (by linarith only [w])
  choose k X h b W using fun n ↦ V (min R (a n)) (lt_min e (y n))
  choose T i H using fun n ↦ I (F _ (V₁ (min_le_left _ _) (h n))) (b n)
  obtain ⟨x,t⟩ := Univalent.cluster (M:=1/δ) L X (fun n ↦
    (b n (mem_closedBall_self p.le)).1)
  have J : Icc (δ/2) δ ∈ L.map T := Ultrafilter.mem_map.mpr (Eventually.of_forall i)
  obtain ⟨r,_,U⟩ := isCompact_Icc.ultrafilter_le_nhds' _ J
  rw [Ultrafilter.coe_map] at U
  have u : Tendsto T (L:Filter ℕ) (𝓝 r) := U
  have J₀ (o : ℂ) (_ : d/8 ≤ ‖o‖) : ∀ᶠ n in (L:Filter ℕ),
      GapAt c (k n) (width o (d/8)) (Γ (width o (d/8))) := by
    obtain ⟨u₀,p₀,V₀⟩ := E (width o (d/8)) (width_pos o (by positivity)) (width_le _ _)
    exact (A.eventually (gt_mem_nhds p₀)).mono fun n l ↦
      V₀ _ (V₁ ((min_le_right _ _).trans l.le) (h n))
  have D := distances L s (all_times s g) J₀
    (show 0 < d/8 by positivity) x (1/d)
  apply Ioo_infinite (lt_add_of_pos_right r d₀)
  apply D.subset
  rintro v ⟨v₀,v₁⟩
  have B₀ : Tendsto (fun n ↦ min R (a n)) (L:Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ ↦ (lt_min e (y _)).le) (fun _ ↦ min_le_right _ _) A
  apply radius L s d₀ B₀ (fun _ ↦ lt_min e (y _)) t
  filter_upwards [u.eventually (ge_mem_nhds v₀),
    (u.add_const d).eventually (le_mem_nhds v₁)] with n l m
  obtain ⟨P,Q⟩ := H n v ⟨l,m⟩
  obtain ⟨z,j,Z⟩ := W n v P
  exact ⟨z,j,Q z j,Z⟩

public theorem via (s : InfiniteReturns c) (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (q : ∀ {v w : ℝ} {k : ℕ}, v ≤ w → S₀ v k → S₀ w k)
    (E : EventuallyGaps c S₀ Γ) (M : ℝ) : Via c M S₀ := by
  refine ⟨q,?_⟩
  intro δ i a
  obtain ⟨r,p,H⟩ := gradual (S₀:=S₀) s g q E i a
  refine ⟨r,r,p,p,?_⟩
  intro k W x X
  obtain ⟨t,h,Y⟩ := H W X
  exact ⟨t,h,fun z m y n l l₀ V _ ↦ Y z m y n l l₀ trivial V⟩

public theorem open_circle (s : InfiniteReturns c) (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (p : 0 < δ) (w : δ ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k : ℕ} {x : ℂ}, Gaps c k Γ →
      closedBall x δ ⊆ patch c k (1/δ) → ∃ b ∈ Icc (δ/2) δ,
      ∀ z ∈ sphere x b, Good c k (fun _ _ ↦ True) z r := by
  have E : EventuallyGaps c (fun _ k ↦ Gaps c k Γ) Γ :=
    fun t i a ↦ ⟨1,one_pos,fun _ h ↦ h t i a⟩
  obtain ⟨r,e,F⟩ := gradual s g (fun _ q ↦ q) E p w
  exact ⟨r,e,F⟩

public theorem rings (s : InfiniteReturns c) (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ Δ : ℝ → ℝ, (∀ t, 0 < t → t ≤ 1 → 0 < Δ t) ∧
      ∀ {k : ℕ} {M : ℝ}, Gaps c k Γ → Rings c k M Δ := by
  choose f p H using fun δ i a ↦ open_circle s g (δ:=δ) i a
  let Δ := fun δ ↦ if j : 0 < δ ∧ δ ≤ 1 then f δ j.1 j.2 else 1
  refine ⟨Δ,?_,?_⟩
  · intro t u v
    rw [show Δ t = _ from dite_eq_left (And.intro u v)]
    exact p t u v
  intro k M W δ i a x X
  obtain ⟨t,u,Y⟩ := H δ i a W X
  refine ⟨t,u,?_⟩
  rw [show Δ δ = _ from dite_eq_left (And.intro i a)]
  exact fun z m y n l l₀ V _ ↦ Y z m y n l l₀ trivial V

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
