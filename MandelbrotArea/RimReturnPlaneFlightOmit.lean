module

public import MandelbrotArea.RimReturnPlaneFlightAvoid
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
# Omitting intervals in a single limiting orbit suffices for eventual gaps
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
open Sweep.LimitPosts
variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

@[expose] public def Omits (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :=
  ∀ x : ℂ, ∀ r t : ℝ, 0 ≤ r → 0 < t → ∃ a ∈ Icc r (r+t), 0 < a ∧
    a ∉ (fun z ↦ dist z x) '' postLimit l c κ₀

public theorem of_null (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B)
    (g : μH[1] (deepLimit (L:Filter ι) c κ₀) = 0) : Omits (L:Filter ι) c κ₀ := by
  intro x r t y p
  by_contra! a
  have V : Icc (r+t/2) (r+t/2+t/2) ⊆
      (fun z ↦ dist z x) '' postLimit (L:Filter ι) c κ₀ := by
    rintro w ⟨m,n⟩
    exact a w ⟨by linarith,by linarith⟩ (by linarith)
  have d := (radial_size (shallow_countable L s b h) V).trans
    (measure_mono (inter_subset_left (s:=deepLimit (L:Filter ι) c κ₀)))
  exact (ENNReal.ofReal_pos.mpr (half_pos p)).not_ge (d.trans_eq g)

public theorem eventual_gap (L : Ultrafilter ι) (h : Omits (L:Filter ι) c κ₀) (p : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in (L:Filter ι), GapAt c (κ₀ i) t ε := by
  let U := fun P : ℂ × ℝ ↦ fun (i : ι) (ε : ℝ) ↦
    ∃ a ∈ Icc P.2 (P.2+t), ∀ j : ℕ, ε ≤ |dist (critical j c / critical (κ₀ i) c) P.1 - a|
  let D := closedBall (0:ℂ) (1/t) ×ˢ Icc 0 (1/t)
  have d : IsCompact D := (isCompact_closedBall _ _).prod isCompact_Icc
  have H (P : ℂ × ℝ) (m : P ∈ D) : ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in (L:Filter ι), ∀ y ∈ ball P w,
      ∀ ε : ℝ, ε ≤ w → U y i ε := by
    obtain ⟨a,⟨u,v⟩,g,F⟩ := h P.1 P.2 t m.2.1 p
    obtain ⟨δ,Y,J⟩ := clear_radius L g F
    refine ⟨δ/4,by positivity,?_⟩
    filter_upwards [J] with i j
    intro y l ε e
    refine ⟨a+(y.2-P.2),⟨by linarith only [u],by linarith only [v]⟩,?_⟩
    intro n
    have Z := mem_ball.mp l
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at Z
    let z := critical n c / critical (κ₀ i) c
    have W := dist_triangle z P.1 y.1
    rw [dist_comm P.1 y.1] at W
    rw [le_abs]
    rcases le_abs.mp (j n) with q|q
    · left
      linarith only [e,q,Z.1,Z.2.2,dist_triangle z y.1 P.1,Y]
    right
    linarith only [e,q,Z.1,Z.2.1,W,Y]
  obtain ⟨ε,o,V⟩ := uniform_compact (U:=U) d H
  refine ⟨ε,o,?_⟩
  filter_upwards [V] with i J
  intro x r a g
  exact J (x,r) ⟨mem_closedBall_zero_iff.mpr (by linarith only [g,a]),
    a,by change r ≤ 1/t; linarith only [g,norm_nonneg x]⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
