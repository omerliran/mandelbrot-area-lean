module

public import MandelbrotArea.RimReturnPlaneSeparatorLift
public import MandelbrotArea.RimReturnPlaneSeparatorSelect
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
# Short preimages of zero with a uniform derivative bound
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- The derivative cap does not depend on what fraction of the return
time is allowed. Only the weakness threshold depends on that fraction. -/
public theorem weak_zeros (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℕ, ∃ θ : ℝ, 0 < θ ∧
      ∀ {k i : ℕ}, Shielded c k B → i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ →
        ‖dyn c (i+1)‖ ≤ θ →
        ∃ m : ℕ, m+1 ≤ i ∧ h*(m+1) ≤ i+1 ∧
          ∃ x, (quad c)^[m+1] x = 0 ∧ dist x (critical i c) < ε*‖critical k c‖ ∧
            ‖mulAt c x (m+1)‖ ≤ C := by
  obtain ⟨α,p,a,F⟩ := Extension.base b
  let U := T/α
  have v : 1 ≤ U := (le_div_iff₀ p).mpr (by rw [one_mul];exact a.trans t)
  have w := one_pos.trans_le v
  let τ := min (ε/8) 1
  let e := min (τ^2) (1/4)
  have r : 0 < τ := by unfold τ;positivity
  have l : 0 < e := by unfold e;positivity
  obtain ⟨δ,u,J⟩ := buffer (one_le_pow₀ (n:=2) v) l (min_le_right ..)
  let d := min 1 (δ/(2*U+3))
  have D : 0 < d := by unfold d; positivity
  have D₀ : d*(2*U+3) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨C,_,G⟩ := select_zero s b (mul_pos D p) r (U^2+2)
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro h
  obtain ⟨θ,o,H⟩ := J h
  refine ⟨θ,o,?_⟩
  intro k i A I K E
  have P := norm_pos_iff.mpr (s.no_center k)
  have L := F s.exceptional_mem.2 A
  have Y : ‖critical i c‖ ≤ U*(α*‖critical k c‖) := by
    rwa [← mul_assoc,show U*α = T from div_mul_cancel₀ _ p.ne']
  have X : dist (critical (i+1) c) c ≤ U^2*(α*‖critical k c‖)^2 := by
    rw [square_distance,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) Y _
  obtain ⟨m,M,N,z,Z,V⟩ := H L s I E X
  obtain ⟨y,g,j,W,v₀,O,g₀⟩ := V.lift L.pos v (min_le_left ..) D₀ r
    (min_le_right ..) (min_le_left ..) Y Z
  have R : α*‖critical k c‖ ≤ ‖critical k c‖ := mul_le_of_le_one_left P.le a
  have R₀ := mul_le_mul_of_nonneg_left R r.le
  have f : LocalMap c k m y (d*α) (U^2+2) := by
    refine ⟨?_,j⟩
    intro x j₀
    rw [mul_assoc] at j₀
    exact (W _ j₀).trans (mul_le_mul_of_nonneg_left R (by positivity))
  obtain ⟨x,U₀,V₀,B₀⟩ := G A (M.trans I) f ⟨v₀,O,g₀.trans_le R₀⟩
  refine ⟨m,M,N,x,U₀,?_,B₀.trans (le_max_right ..)⟩
  linarith only [V₀,dist_triangle x y (critical i c),g,R₀,
    mul_le_mul_of_nonneg_right (show τ ≤ ε/8 from min_le_left ..) P.le,
    mul_pos q P]

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
