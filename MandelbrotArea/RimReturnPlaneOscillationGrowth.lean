module

public import MandelbrotArea.RimReturnPlaneOscillationPair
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Uniform expansion forced by motion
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Oscillation
open Turning
open Revisit Pivot Still

/-- Uniform expansion and strength at the first label, derived just
from motion at the second. -/
public theorem growth (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ γ θ d : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < θ ∧ 0 < d ∧
      ∀ {k i j : ℕ} {R : ℝ}, Moving c k i j B T L α ε R d →
        θ ≤ ‖dyn c (i+1)‖ ∧ (1+γ)*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  obtain ⟨N,θ,r,d,o,m,l,F⟩ := Still.local_count s f b t u p v e
  obtain ⟨δ,q,G⟩ := prefix_count s b (show 1 ≤ T+1 by linarith only [t]) (half_pos m) N
  let y := min 1 (min (r/2) (min d δ))
  have Y : 0 < y := lt_min one_pos (lt_min (half_pos m) (lt_min l q))
  obtain ⟨A,B₀⟩ := le_min_iff.mp (le_refl y)
  obtain ⟨C,E⟩ := le_min_iff.mp B₀
  obtain ⟨D,J⟩ := le_min_iff.mp E
  refine ⟨min δ 1,θ,y,lt_min q one_pos,min_le_right ..,o,Y,?_⟩
  intro k i j R h
  have V := norm_pos_iff.mpr (s.no_center k)
  have I := h.first.le.trans h.last
  let S := Moment.visits c k i (Moment.point c k i) (r/2)
  have P : i ∈ S := mem_visits.mpr ⟨le_rfl,(dist_self _).le.trans (half_pos m).le⟩
  have X := F h.shield (h.small.trans_le D) h.last h.bound h.pos h.center h.cost h.motion S
    (by
      intro n H
      obtain ⟨Z,K⟩ := mem_visits.mp H
      rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ V] at K
      refine ⟨Z.trans I,budget h (Z.trans h.first.le),?_⟩
      linarith only [K,h.gap,mul_le_mul_of_nonneg_right C V.le,
        dist_triangle (critical n c) (critical i c) (critical j c)])
  refine ⟨X.2 _ P,(mul_le_mul_of_nonneg_right
    (add_le_add_right (min_le_left ..) 1) (norm_nonneg _)).trans ?_⟩
  apply G h.shield h.first h.last _ X.1
  · rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ V,dist_comm]
    exact (relax h J).gap
  rw [Moment.point,norm_div,div_le_iff₀ V]
  exact left h A
end Oscillation
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
