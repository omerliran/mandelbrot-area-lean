module

public import MandelbrotArea.RimReturnPlaneClearEarlier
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

/-!
# A minimum estimate through any nearby preimage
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

/-- The critical value at an isolated branch cannot lie far above
the record value once the branch starts on the prescribed scale. -/
public lemma isolate (p : 0 < r)
    (V : Rescaling.Branch c n i 32 (32*(2*r)))
    (H : ∀ x : ℂ, (quad c)^[i] x = 0 → dist x c ≤ 2*r →
      dist x c*‖deriv ((quad c)^[i]) x‖ ≤ R) :
    ‖critical i c‖ ≤ 2*R := by
  obtain ⟨x,X,Q⟩ := V.zero
  have g : dist x c ≤ 2*r := by linarith only [Q]
  have h : ball x (32*r) ⊆ ball c (32*(32*(2*r))) :=
    ball_subset_ball' (by linarith only [g,p])
  have W := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    (V.univalent.mono h) (z:=c) (by rw [dist_comm];linarith only [g,p])).1
  rw [X,dist_zero_right,dist_comm c,← critical_eq] at W
  linarith only [W,H x X g]

/-- Any record above a fixed threshold bounds the minimum through
every depth with a nearby root. The index of this earlier visit
can depend on the depth. -/
public theorem compare_record (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ A K : ℝ, 1 ≤ A ∧ 1 ≤ K ∧ ∀ {c x : ℂ} {k h i : ℕ},
      InfiniteReturns c → Shielded c k B → h < k →
      (∀ j ≤ h, ‖critical h c‖ ≤ ‖critical j c‖) →
      A*‖critical k c‖ < ‖critical h c‖ →
      (quad c)^[i] x = 0 → dist x c ≤ C*‖critical k c‖^2 →
        ∃ j ≤ i, ‖critical j c‖ ≤ K*‖critical h c‖ := by
  obtain ⟨A,K,t,u,H⟩ := at_zero b (C:=2*C) (by linarith only [a])
  obtain ⟨D,o,G⟩ := early_branch b a (le_refl 32)
  refine ⟨max A D,2*K,t.trans (le_max_left ..),by linarith only [u],?_⟩
  intro c x k h i s U l m Y X V
  rcases le_or_gt h i with g|g
  · exact ⟨h,g,le_mul_of_one_le_left (norm_nonneg _) (by linarith only [u])⟩
  have P := norm_pos_iff.mpr (s.no_center k)
  have R := norm_pos_iff.mpr (s.no_center h)
  have J := (mul_le_mul_of_nonneg_right (le_max_left A D) P.le).trans_lt Y
  by_contra! Z
  have O (j) (z : j < i+1) : D*‖critical k c‖ < ‖critical j c‖ :=
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) P.le).trans_lt Y).trans_le
      ((le_mul_of_one_le_left R.le (by linarith only [u])).trans (Z j (by omega)).le)
  obtain ⟨j,d,F⟩ := G s U (show i+1 ≤ k by omega) O ⟨i,by omega,x,X,V⟩
  rw [mul_assoc (2:ℝ) C] at F
  have X₀ := isolate (mul_pos (one_pos.trans_le a) (sq_pos_of_pos P)) F
    (R:=K*‖critical h c‖) (fun y W N ↦ H s U l m J (show j < h by omega) W (by rwa [mul_assoc]))
  exact (Z j (by omega)).not_ge (by rwa [mul_assoc])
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
