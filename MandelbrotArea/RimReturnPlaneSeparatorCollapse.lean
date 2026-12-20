module

public import MandelbrotArea.RimReturnPlaneSeparatorTerminalLift
public import MandelbrotArea.RimReturnPlaneSeparatorLongZeros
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
# Change in precritical distance before the next change in center distance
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

/-- One lower bound on the starting derivative suffices to force
a dynamical preimage at the last visit with a much longer interval
of nearly constant parameter distance. -/
public theorem after_drop (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < δ) (e : 0 < η)
    (a : 0 < β) (q : β < 1) (u : 0 < ε) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {i n : ℕ}, Shielded c k B → i < k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → η ≤ ‖dyn c (i+1)‖ →
      i ≤ n → k-i ≤ n+1 → (1+δ)*proximity c k ≤ proximity c n →
      ∃ h, 0 < h ∧ (N+1)*h ≤ k-i ∧
        β*proximity c k ≤ proximity c (k+(N+1)*h) ∧
        ∃ x, (quad c)^[h] x = 0 ∧ dist x (critical k c) ≤ ε*‖critical k c‖ := by
  obtain ⟨_,_,G⟩ := long_zeros s f b u
  obtain ⟨θ,o,H⟩ := G a q N
  let C := 256*scaleCost*B^2/η
  have R := one_pos.trans_le Span.scale_one
  have v : 0 < C := by unfold C; positivity
  filter_upwards [early_copy s f b t p v o 1] with k F
  intro i n y I X E J L W
  have Y : ‖dyn c (k+1)‖ ≤ C*‖dyn c (i+1)‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left E v.le)
    unfold C
    rw [div_mul_cancel₀ _ e.ne']
    exact PhaseTube.shielded_slope s.exceptional_mem.2 b y
  obtain ⟨j,m,_,D,Z⟩ := F y I X J L W Y
  obtain ⟨Q,l,l₀,_,Q₀,A,P,V⟩ := H y (show j ≤ k by omega) D Z
  exact ⟨l*Q,Nat.mul_pos l₀ Q₀,A.trans m,P,V⟩

/-- The first critical orbit position can be weak at a much earlier
time than the last one. No gain in center distance is assumed. -/
public theorem collapse (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (e : 0 < η) (u : 0 < ε)
    (a : 0 < β) (q : β < 1) (N : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {k i : ℕ}, Shielded c k B → η ≤ ‖dyn c (k+1)‖ →
      i ≤ k → ‖dyn c (i+1)‖ ≤ θ → dist (critical i c) (critical k c) ≤ θ*‖critical k c‖ →
      ∃ h, 0 < h ∧ (N+1)*h ≤ i+1 ∧
        β*proximity c k ≤ proximity c (k+(N+1)*h) ∧
        ∃ y, (quad c)^[k+h] y = 0 ∧ dist y c < ε*‖critical k c‖^2 := by
  obtain ⟨d,D,H⟩ := terminal_lift b e u
  obtain ⟨_,_,G⟩ := long_zeros s f b D
  obtain ⟨θ,o,F⟩ := G a q N
  refine ⟨θ,o,?_⟩
  intro k i y E I X V
  obtain ⟨Q,m,g,_,v,A,P,x,R,Z⟩ := F y I X V
  obtain ⟨z,S,L,_⟩ := H s y E R Z
  exact ⟨m*Q,Nat.mul_pos g v,A,P,z,S,L⟩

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
