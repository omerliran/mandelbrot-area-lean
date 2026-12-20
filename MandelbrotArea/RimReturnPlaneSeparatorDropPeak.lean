module

public import MandelbrotArea.RimReturnPlaneSeparatorPeak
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
# An initial strong visit or a strict record at every forward drop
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

/-- Only an actual root, shielding and a gap in initial visits
are required. The control at the selected peak is uniform. -/
public theorem peak_before (b : 1 ≤ B) (a : 1 ≤ C) (t : 32 ≤ T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h ≤ k →
      (∀ i < h, A*‖critical k c‖ < ‖critical i c‖) →
      (∃ i < h, ∃ z, (quad c)^[i] z = 0 ∧ dist z c ≤ C*‖critical k c‖^2) →
      ∃ i < h, Peak c i T ∧ T < ‖critical k c‖*‖dyn c i‖ ∧
        ‖critical i c‖ ≤ 4*C*‖critical k c‖^2*‖dyn c i‖ := by
  obtain ⟨A,o,G⟩ := early_branch b a t
  refine ⟨max A (4*C*T),o.trans (le_max_left ..),?_⟩
  intro c k h s F p D X
  have r := norm_pos_iff.mpr (s.no_center k)
  obtain ⟨i,I,w⟩ := G s F p (fun j x ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_max_left ..) r.le) (D j x)) X
  have H := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right ..) r.le) (D i I)
  have v : 0 < i := by
    by_contra! q
    obtain rfl : i = 0 := by omega
    obtain ⟨z,Z,V⟩ := w.zero
    change z = 0 at Z
    subst z
    rw [dist_zero_left] at V
    have O : ‖critical 0 c‖ < 2*C*‖critical k c‖^2 := by
      rw [critical_eq]
      exact lt_of_mul_lt_mul_left V (by linarith only [t])
    have U := mul_pos (one_pos.trans_le a) r
    linarith only [mul_le_mul_of_nonneg_left (critical_bound s.exceptional_mem.1 k) U.le,
      mul_le_mul_of_nonneg_left t U.le,U,H,O]
  exact ⟨i,I,peak s v r a w H⟩

/-- For an arbitrary drop no later than twice the shielded time,
either there is a strong visit in the initial interval of the same
length or a phase logarithmic derivative peak occurs there. -/
public theorem drop_or_peak (s : InfiniteReturns c) (b : 1 ≤ B) (d₀ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 32 ≤ T →
      ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ {k n : ℕ}, Shielded c k B → n ≤ 2*k →
      (1+δ)*proximity c n ≤ proximity c k →
      (∃ m < n-k, ‖critical m c‖ ≤ A*‖critical k c‖ ∧ η ≤ ‖dyn c (m+1)‖) ∨
      (∃ i < n-k, Peak c i T ∧ T < ‖critical k c‖*‖dyn c i‖ ∧
        ‖critical i c‖ ≤ 4*C*‖critical k c‖^2*‖dyn c i‖) := by
  obtain ⟨C,a,H⟩ := early_root s b d₀
  refine ⟨C,a,?_⟩
  intro T t
  obtain ⟨A,w,G⟩ := peak_before b a t
  obtain ⟨J,η,u,p,Q⟩ := Subperiod.retained
  refine ⟨J*A,η,one_le_mul_of_one_le_of_one_le u w,p,?_⟩
  intro k n F e D
  have r := norm_pos_iff.mpr (s.no_center k)
  by_cases P : ∃ i < n-k, ‖critical i c‖ ≤ A*‖critical k c‖
  · obtain ⟨m,M,O,V⟩ := Q s.exceptional_mem.2 (mul_pos (one_pos.trans_le w) r) P
    exact Or.inl ⟨m,M,by rwa [mul_assoc],V⟩
  push Not at P
  exact Or.inr (G s F (by omega) P (H F (by omega) D))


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
