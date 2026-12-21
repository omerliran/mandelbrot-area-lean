module

public import MandelbrotArea.RimReturnPlaneLinearResponseTrack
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
# An affine parameter disk with control in the initial state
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
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Tangent
open Coupling Concentration

public structure Tube (c : ℂ) (n : ℕ) (R L : ℝ) : Prop where
  rad : 0 < R
  thickness : 0 < L
  end_value : 0 < ‖critical n c‖
  tangent : R*‖deriv (critical n) c‖ = 4*‖critical n c‖
  first : ∀ a : ℂ, dist a c ≤ R → ∀ i < n, critical i a ≠ 0
  approx : ∀ a y : ℂ, dist a c ≤ R → dist y a ≤ L →
    ‖(quad a)^[n] y-critical n c-(a-c)*deriv (critical n) c‖ ≤ ‖critical n c‖/8

public lemma slope_eq (s : InfiniteReturns c) (i : ℕ) :
    ‖deriv (critical i) c‖ = ‖velocity c i‖*‖critical i c‖ := by
  rw [velocity,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (s.no_center i))]

public lemma earlier_nonzero (s : InfiniteReturns c) (h : 24*R*before c n ≤ 1)
    (d : dist a c ≤ R) (j : i < n)
    (e : ‖critical i a-critical i c-(a-c)*deriv (critical i) c‖ ≤ 1/8*‖critical i c‖) :
    critical i a ≠ 0 := by
  intro Q
  have A : ‖velocity c i‖ ≤ before c n :=
    Finset.single_le_sum (f := fun l ↦ ‖velocity c l‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr j)
  have G : dist a c*‖velocity c i‖ ≤ R*before c n :=
    mul_le_mul d A (norm_nonneg _) (dist_nonneg.trans d)
  rw [Q,zero_sub] at e
  have K := norm_sub_norm_le (-critical i c) ((a-c)*deriv (critical i) c)
  rw [norm_neg,norm_mul,← dist_eq_norm,slope_eq s] at K
  have p := norm_pos_iff.mpr (s.no_center i)
  linarith only [K,e,p,mul_le_mul_of_nonneg_right G p.le,mul_le_mul_of_nonneg_right h p.le]

public theorem tube (b : 1 ≤ B) :
    ∃ δ > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k →
      0 < R → R*‖velocity c n‖ = 4 → 24*R*before c n ≤ 1 →
      R^2*moment c n ≤ δ*‖critical k c‖^2 →
      Tube c n R (δ*‖critical k c‖^2) := by
  obtain ⟨θ,t,H⟩ := affine b (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨θ/2,by positivity,?_⟩
  intro c k n R s U I p W J O
  have v := norm_pos_iff.mpr (s.no_center k)
  have Y : 0 < θ/2*‖critical k c‖^2 := by positivity
  have Z : θ/2*‖critical k c‖^2+R^2*moment c n ≤ θ*‖critical k c‖^2 := by
    linarith only [O]
  refine ⟨p,Y,norm_pos_iff.mpr (s.no_center n),?_,?_,?_⟩
  · rw [slope_eq s,← mul_assoc,W]
  · intro a d i j
    apply earlier_nonzero s J d j
    rw [critical_eq i a]
    exact H s U I d (by simpa only [dist_self] using Y.le : dist a a ≤ _) J Z i j.le
  · intro a y d l
    exact (H s U I d l J Z n le_rfl).trans_eq (by ring)
end Tangent
end Allowance
end Intervals
end Response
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
