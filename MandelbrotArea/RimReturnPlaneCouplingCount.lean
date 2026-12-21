module

public import MandelbrotArea.RimReturnPlaneCouplingTransfer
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
# A count from a later signed sum at the new scale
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

namespace Coupling

/-- A substantial later sum forces a derivative floor at every
sufficiently close earlier visit. -/
public theorem earlier (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (p : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ} {K : ℝ}, Shielded c k B →
      Bound c k K → i ≤ j → j ≤ k → η ≤ ‖dyn c (j+1)‖ →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      (∃ l : ℕ, j ≤ l ∧ l ≤ k ∧ α*K ≤ ‖partialSum c (l+1)‖) →
      η*α/2 ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨d,v,H⟩ := coupled s f b t g (show 0 < η*α/2 by positivity)
  refine ⟨d,v,?_⟩
  rintro k i j K h a u l X I Y Z ⟨m,y,z,w⟩
  have P := positive a
  have Q := H h a u l X I Y Z (m-j) (by omega)
  rw [Nat.sub_add_cancel y,norm_sub_rev] at Q
  have G := (norm_sub_norm_le _ _).trans Q
  rw [norm_mul,norm_mul] at G
  have F := mul_le_mul_of_nonneg_left (a.sums (m-j+i) (by omega))
    (norm_nonneg (dyn c (i+1)))
  have L := mul_le_mul X w (mul_pos p P).le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ P
  linarith only [G,F,L]

public theorem count (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (p : 0 < α) :
    ∃ R θ : ℝ, ∃ N : ℕ, 0 < R ∧ 0 < θ ∧
    ∀ {k j : ℕ} {K : ℝ}, Shielded c k B → Bound c k K → j ≤ k →
      η ≤ ‖dyn c (j+1)‖ → ‖Moment.point c k j‖ ≤ T →
      (∃ l : ℕ, j ≤ l ∧ l ≤ k ∧ α*K ≤ ‖partialSum c (l+1)‖) →
      (visits c k k (Moment.point c k j) R).card ≤ N ∧
        ∀ i ∈ visits c k k (Moment.point c k j) R, θ ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨d,r,H⟩ := earlier s f b (show 1 ≤ T+1 by linarith only [t]) g p
  obtain ⟨R,θ,N,u,v,G⟩ := local_window b t g (show 0 < η*α/2 by positivity) r
  refine ⟨R,θ,N,u,v,?_⟩
  intro k j K w D l z P A
  apply G s w l z P
  have J := P.trans (show T ≤ T+1 by linarith)
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))] at J
  exact fun i a x y ↦ H w D a l z x J y A
end Coupling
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
