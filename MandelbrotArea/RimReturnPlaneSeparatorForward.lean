module

public import MandelbrotArea.RimReturnPlaneSeparatorFirst
public import MandelbrotArea.RimReturnPlaneSeparatorRate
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
# Long forward windows starting at weak visits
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

/-- On a shielded prefix one time works for every weak visit.
No shielding is required at or beyond the new endpoint. -/
public theorem forward (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ N : ℕ, ∀ α : ℝ, 0 < α → α < 1 →
      ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, ∀ {i : ℕ}, Shielded c k B → i ≤ k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
        let m := first_strong c k A η
        N*(m+1) ≤ i+1 ∧ ‖critical m c‖ ≤ A*‖critical k c‖ ∧ η ≤ ‖dyn c (m+1)‖ ∧
          α*proximity c k ≤ proximity c (i+N*(m+1)) := by
  obtain ⟨A,η,a,y,H⟩ := common_time b t
  refine ⟨A,η,a,y,?_⟩
  intro N α p q
  obtain ⟨d,θ,o,r,F⟩ := H N
  obtain ⟨δ,e,G⟩ := delay s f b t p q o
  refine ⟨min θ δ,lt_min r e,?_⟩
  filter_upwards [G] with k J
  intro i h I u V
  obtain ⟨X,Y,W,Z⟩ := F s h I u (V.trans (min_le_left ..))
  exact ⟨X,Y,W,J h I u (V.trans (min_le_right ..)) (X.trans (Nat.succ_le_succ I)) Z⟩

/-- Under failure, a fixed forward drop starting from a weak visit
requires a long time measured in units of the earlier period. -/
public theorem forward_scale (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (p : 0 < α) (q : α < 1) (t : 1 < L) (A : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, Shielded c k B → ‖dyn c (k+1)‖ ≤ θ →
      ∀ n, L^(n-k)*‖critical k c‖ ≤ A → α*proximity c k ≤ proximity c n := by
  obtain ⟨j,g⟩ := pow_unbounded_of_one_lt (4:ℝ) t
  obtain ⟨T,η,u,v,F⟩ := forward s f b (T:=1) le_rfl
  obtain ⟨θ,o,G⟩ := F (2*j) α p q
  refine ⟨θ,o,?_⟩
  filter_upwards [G,short_scale s b t A g u v] with k Y H
  intro h E n Z
  let m := first_strong c k T η
  obtain ⟨_,X,W,D⟩ := Y h le_rfl (by rw [one_mul]) E
  have V : η ≤ 2*T*‖critical k c‖*‖dyn c m‖ := by
    rw [Rescaling.critical_step] at W
    unfold m
    linarith only [W,mul_le_mul_of_nonneg_right X (norm_nonneg (dyn c (first_strong c k T η)))]
  have e := lt_of_not_ge (fun R ↦ H h (n-k) m R V Z)
  apply D.trans
  apply proximity_mono
  change n ≤ k + 2*j*(m+1)
  rw [Nat.mul_succ]
  omega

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
