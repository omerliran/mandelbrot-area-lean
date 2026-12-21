module

public import MandelbrotArea.RimReturnPlaneEchoScale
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
# Return estimates for any given deep contact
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

namespace Switch
variable {X₆ G₆ Z₆ : ℕ → ℂ} {Φ : ℕ → ℂ → ℂ}
variable {c₀ c₁ t₁ : ℝ}

namespace Active
open Response.Suffix
variable {Ψ : ℕ → ℕ → ℂ → ℂ} {J₇ J₈ L₇ : ℝ}

namespace Echo
open Gap.ContactsAtScale
variable {r₂ s₂ : ℝ}

/-- Estimates valid for every deep contact at a controlled radius. -/
public theorem depth (b : 1 ≤ B) (t : 1 ≤ L) (p : 0 < δ) :
    ∃ T η : ℝ, 1 ≤ T ∧ 0 < η ∧ ∀ {c : ℂ} {n m i : ℕ} {R : ℝ}
      {g : ℂ → ℂ} {v : ℂ}, InfiniteReturns c → Shielded c n B →
      ‖critical n c‖ ≤ R → R ≤ L*‖critical n c‖ →
      Hit c n m R g v → δ ≤ 1-‖v‖ → i+1 = n-m → Sweep.Split c n m i T η := by
  obtain ⟨α,o,_,H⟩ := Extension.base b
  have D₀ := one_pos.trans_le Span.scale_one
  let M := 128*(B*scaleCost)*B*(L+1)^2
  let T := max (L+1) (32*L/δ^2)
  let η := min (min (α*δ/(32*L)) (δ^3/(4*M))) (δ^2/(256*L))
  have M₀ : 0 < M := by unfold M;positivity
  have d : 0 < η := by unfold η;positivity
  have x : L+1 ≤ T := le_max_left _ _
  have y : 32*L ≤ T*δ^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have d₁ : η*(32*L) ≤ α*δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _))
  have d₂ : η*(4*M) ≤ δ^3 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  have d₃ : η*(256*L) ≤ δ^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨T,η,by linarith only [x,t],d,?_⟩
  intro c n m i R g v S h P W A O I
  have s := S.exceptional_mem.2
  have z := norm_pos_iff.mpr (S.no_center n)
  have w := A.prior
  have Z : ‖critical m c‖ ≤ (L+1)*‖critical n c‖ := by
    have G := dist_triangle (critical m c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at G
    linarith only [A.interior,W,G]
  have J : ‖critical n c‖*‖dyn c m‖ ≤ M := by
    have G := pow_le_pow_left₀ (norm_nonneg _) Z 2
    rw [mul_pow] at G
    have U := (PhaseHull.standard s b h).slope s w.le G
    rwa [Real.sqrt_sq z.le] at U
  obtain ⟨Q,N⟩ := Sweep.transfer s A I P p O
  refine ⟨I,w,Z.trans (mul_le_mul_of_nonneg_right x z.le),?_,?_,?_,?_⟩
  · rw [Rescaling.critical_step]
    apply le_of_mul_le_mul_left _ (one_pos.trans_le t)
    linarith only [d₁,mul_le_mul_of_nonneg_left (Sweep.depth_floor s A P p O) o.le,
      mul_le_mul_of_nonneg_right ((H s h).earlier m w.le) (show 0 ≤ L*‖dyn c m‖ by positivity),
      mul_le_mul_of_nonneg_right W (show 0 ≤ α*‖dyn c m‖ by positivity),
      mul_nonneg z.le (norm_nonneg (dyn c m))]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
    linarith only [N,W,mul_le_mul_of_nonneg_right y z.le]
  · rw [Rescaling.critical_step]
    have K := mul_le_mul_of_nonneg_left (Sweep.carry A I p O).2 z.le
    apply le_of_mul_le_mul_left _ M₀
    linarith only [K,mul_le_mul_of_nonneg_right J (norm_nonneg (dyn c (i+1))),
      mul_le_mul_of_nonneg_right d₂ (show 0 ≤ ‖critical n c‖*‖dyn c n‖ by positivity)]
  rw [Rescaling.critical_step c n]
  apply le_of_mul_le_mul_left _ (one_pos.trans_le t)
  linarith only [Q,mul_le_mul_of_nonneg_right W (norm_nonneg (dyn c n)),
    mul_le_mul_of_nonneg_right d₃ (norm_nonneg (dyn c (i+1)))]
end Echo
end Active
end Switch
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
