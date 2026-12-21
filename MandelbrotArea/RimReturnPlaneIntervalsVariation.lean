module

public import MandelbrotArea.RimReturnPlaneIntervalsDisjoint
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
# Maximum total score on disjoint intervals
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

/-- The largest sum allowed by disjoint intervals with arbitrary
real scores, including negative scores. The family can be empty. -/
@[expose] public def values (g : ℕ × ℕ → ℝ) (n : ℕ) :=
  {r : ℝ | ∃ I : Finset (ℕ × ℕ), Separate n I ∧ ∑ t ∈ I, g t = r}

@[expose] public def variation (g : ℕ × ℕ → ℝ) (n : ℕ) := sSup (values g n)

public lemma zero_mem (g : ℕ × ℕ → ℝ) (n : ℕ) : 0 ∈ values g n :=
  ⟨∅,vacuous _,Finset.sum_empty⟩

public lemma finite (g : ℕ × ℕ → ℝ) (n : ℕ) : (values g n).Finite := by
  let S := Finset.range (n+1)
  apply (Finset.finite_toSet ((S ×ˢ S).powerset.image
    (fun I ↦ ∑ t ∈ I, g t))).subset
  rintro r ⟨I,H,rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨I,Finset.mem_powerset.mpr ?_,rfl⟩
  intro t y
  obtain ⟨l,k⟩ := H.bounds _ y
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩

public lemma lower (h : Separate n I₂) (g : ℕ × ℕ → ℝ) :
    ∑ t ∈ I₂, g t ≤ variation g n :=
  le_csSup (finite g n).bddAbove ⟨I₂,h,rfl⟩

public lemma upper
    (p : ∀ I, Separate n I → ∑ t ∈ I, g₀ t ≤ r) : variation g₀ n ≤ r := by
  apply csSup_le ⟨_,zero_mem ..⟩
  rintro _ ⟨I,H,rfl⟩
  exact p I H

public lemma attained (g : ℕ × ℕ → ℝ) (n : ℕ) :
    ∃ I, Separate n I ∧ ∑ t ∈ I, g t = variation g n :=
  Set.Nonempty.csSup_mem ⟨_,zero_mem ..⟩ (finite g n)

public lemma nonneg (g : ℕ × ℕ → ℝ) (n : ℕ) : 0 ≤ variation g n :=
  le_csSup (finite g n).bddAbove (zero_mem ..)

public lemma mono (g : ℕ × ℕ → ℝ) : Monotone (variation g) := by
  intro i j h
  apply upper
  exact fun _ q ↦ lower (extend q h) _

public theorem charge (g : ℕ × ℕ → ℝ) (v : i < j) :
    g (i,j) ≤ variation g j - variation g i := by
  obtain ⟨I,H,E⟩ := attained g i
  obtain ⟨y,A⟩ := append H v
  have K := lower A g
  rw [Finset.sum_insert y,E] at K
  exact le_sub_iff_add_le.mpr K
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
