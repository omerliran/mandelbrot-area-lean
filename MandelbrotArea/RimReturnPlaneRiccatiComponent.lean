module

public import MandelbrotArea.RimReturnPlaneRiccatiDisk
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
# A component of exact period from square sums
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

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

public theorem component (t : 1 ≤ T) (m : 1 ≤ M) :
    ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ} {R L : ℝ},
      InfiniteReturns c → Window c n R L M θ →
      (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖^2 ≤ T*R) →
      (4 ≤ L*‖velocity c n‖ ∨ 8*proximity c n < L) →
      ∃ H : ↑components, period H = n+1 ∧ Periods.score c H ≤ D := by
  obtain ⟨θ,C,p,q,F⟩ := disk m
  have z := one_pos.trans_le t
  refine ⟨θ,max ((6*C*T)^2) ((3*T/θ)^2),p,by positivity,?_⟩
  intro c n R L s h Y X
  have G := F s h
  have V : 4 ≤ L*‖velocity c n‖ := by
    rcases X with x|x
    · exact x
    by_contra! Z
    linarith only [Signed.far s G Z.le,x]
  obtain ⟨H,w,_,r,y⟩ := Signed.marked s G V
  refine ⟨H,w,?_⟩
  rcases Y with u|u
  · exact r.trans (le_max_of_le_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left u (by positivity)) 2))
  have f := h.source
  apply y.trans
  apply le_max_of_le_right
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [div_le_div_iff₀ (mul_pos p f) p]
  linarith only [mul_le_mul_of_nonneg_right u p.le]

public theorem coverage (t : 1 ≤ T) (m : 1 ≤ M) :
    ∃ θ > (0:ℝ), ∀ {c : ℂ}, InfiniteReturns c →
      (∃ᶠ n in atTop, ∃ R L : ℝ, Window c n R L M θ ∧
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖^2 ≤ T*R) ∧
        (4 ≤ L*‖velocity c n‖ ∨ 8*proximity c n < L)) → Ample c := by
  obtain ⟨θ,D,p,q,H⟩ := component t m
  refine ⟨θ,p,?_⟩
  intro c s G
  apply VariableDisk.repeated q
  exact G.mono fun _ ⟨_,_,h,Y,X⟩ ↦ H s h Y X
end Riccati
end Signed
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
