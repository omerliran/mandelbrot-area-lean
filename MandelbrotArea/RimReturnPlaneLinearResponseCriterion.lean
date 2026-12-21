module

public import MandelbrotArea.RimReturnPlaneLinearResponseComponent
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
# Coverage from a single terminal jump in velocity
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

/-- Both tests use only labels strictly before the terminal one
on the side of the comparison involving sums. -/
@[expose] public def Jump (c : ℂ) (k n : ℕ) (C : ℝ) : Prop :=
  96*before c n < ‖velocity c n‖ ∧
  C*moment c n ≤ ‖critical k c‖^2*‖velocity c n‖^2

public lemma jump_radius (h : Jump c k n (16/δ)) (p : 0 < δ) :
    ∃ R > (0:ℝ), R*‖velocity c n‖ = 4 ∧ 24*R*before c n ≤ 1 ∧
      R^2*moment c n ≤ δ*‖critical k c‖^2 := by
  have A : 0 ≤ before c n := by unfold before;positivity
  have u : 0 < ‖velocity c n‖ := lt_of_le_of_lt (by positivity) h.1
  refine ⟨4/‖velocity c n‖,by positivity,div_mul_cancel₀ _ u.ne',?_,?_⟩
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ u]
    linarith only [h.1]
  · have E := h.2
    rw [div_mul_eq_mul_div,div_le_iff₀ p] at E
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [E]

public theorem jump_component (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {c : ℂ} {k n : ℕ},
      InfiniteReturns c → Shielded c k B → n ≤ k →
      (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) →
      Jump c k n C →
      ∃ H : ↑components, period H = n+1 ∧ Periods.score c H ≤ D := by
  have W := one_pos.trans_le t
  obtain ⟨δ,p,H⟩ := component b
  refine ⟨16/δ,max ((192*T)^2) ((3*T^2/δ)^2),by positivity,by positivity,?_⟩
  intro c k n s U I A J
  obtain ⟨R,r,w,j,o⟩ := jump_radius J p
  obtain ⟨V,v,_,G,F⟩ := H s U I r w j o
  refine ⟨V,v,?_⟩
  rcases A with g|g
  · exact G.trans (le_max_of_le_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left g (by norm_num)) 2))
  · apply F.trans
    apply le_max_of_le_right
    apply pow_le_pow_left₀ (by positivity) _ 2
    have y := norm_pos_iff.mpr (s.no_center k)
    rw [div_le_div_iff₀ (by positivity) p]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) g 2) p.le]

public theorem jump_coverage (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ C > (0:ℝ), ∀ {c : ℂ}, InfiniteReturns c →
      (∃ᶠ n in atTop, ∃ k ≥ n, Shielded c k B ∧
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) ∧
        Jump c k n C) → Ample c := by
  obtain ⟨C,D,p,q,H⟩ := jump_component b t
  refine ⟨C,p,?_⟩
  intro c s G
  apply VariableDisk.repeated q
  exact G.mono fun _ ⟨_,I,U,A,J⟩ ↦ H s U I A J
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
