module

public import MandelbrotArea.RimReturnPlaneStillMany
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
# A moving label moves all its nearby orbit positions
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
namespace Still
open Revisit Pivot

/-- At a moving label, all sufficiently close positions move at
the same parameter. Only the earlier weight is used for the pair. -/
public theorem neighbors (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ δ d : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < d ∧ ∀ {k i j : ℕ} {R : ℝ} {a : ℂ},
      Shielded c k B → ‖critical k c‖ < d → i ≤ k → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < R → R ≤ proximity c k → weights c i*R ≤ L*‖critical k c‖^2 →
      a ∈ closedBall c (α*R) → ε*‖critical k c‖ < ‖critical i a-critical i c‖ →
      dist (critical j c) (critical i c) ≤ δ*‖critical k c‖ →
      ‖critical j c‖ ≤ (T+1)*‖critical k c‖ ∧
        ε/2*‖critical k c‖ < ‖critical j a-critical j c‖ := by
  have t₁ : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨M,d,m,r,G⟩ := outer s f b t₁ u p v
  let C := M+(T+1)
  have o : 0 < C := add_pos m (one_pos.trans_le t₁)
  obtain ⟨D,q,H⟩ := uniform_flat s f b t₁ v (show 0 < ε/4/C by positivity)
  let δ := min D (min 1 (ε/4))
  have Z : δ ≤ D := min_le_left ..
  have A : δ ≤ 1 := le_trans (min_le_right ..) (min_le_left ..)
  have B : δ ≤ ε/4 := le_trans (min_le_right ..) (min_le_right ..)
  refine ⟨δ,d,by unfold δ;positivity,A,r,?_⟩
  intro k i j R a U Y I J Q y X P V E N
  have K := norm_nonneg (critical k c)
  have X₁ := (mem_closedBall.mp V).trans (mul_le_mul_of_nonneg_left X p.le)
  have Q₁ : ‖critical i c‖ ≤ (T+1)*‖critical k c‖ := by linarith only [Q,K]
  have Q₂ : ‖critical j c‖ ≤ (T+1)*‖critical k c‖ := by
    rw [dist_eq_norm] at N
    linarith only [Q,N,norm_sub_norm_le (critical j c) (critical i c),
      mul_le_mul_of_nonneg_right A K]
  have L₀ (x z : ℕ) (l : x < z) (j₀ : z ≤ k) (w : x ≤ i)
      (h : ‖critical x c‖ ≤ (T+1)*‖critical k c‖)
      (n : dist (critical z c) (critical x c) ≤ δ*‖critical k c‖) :
      dist (critical z a) (critical x a) ≤ ε/4*‖critical k c‖ := by
    have F := (H U l j₀ h (n.trans (mul_le_mul_of_nonneg_right Z K))).2 a
      (mem_closedBall.mpr X₁)
    have D₀ := gap_clear c k a (mem_ball.mpr (X₁.trans_lt
      (mul_lt_of_lt_one_left (proximity_pos s.exceptional_mem.2 k) v))) x
      (by omega)
    rw [dist_comm,dist_eq_norm,div_sub_one D₀,norm_div,div_lt_iff₀ (norm_pos_iff.mpr D₀)] at F
    have W := G U Y (w.trans I) h X₁
      ((mul_le_mul_of_nonneg_left (mem_closedBall.mp V) (weights_pos c x).le).trans
        ((mul_le_mul (weights_mono c w) (mul_le_of_le_one_left y.le v.le)
          (mul_pos p y).le (weights_pos c i).le).trans P))
    have R₀ : ‖critical x a‖ ≤ C*‖critical k c‖ := by
      unfold C
      linarith only [W,h,norm_sub_norm_le (critical x a) (critical x c)]
    rw [dist_eq_norm]
    apply F.le.trans
    apply (mul_le_mul_of_nonneg_left R₀ (by positivity : 0 ≤ ε/4/C)).trans_eq
    rw [← mul_assoc,div_mul_cancel₀ _ o.ne']
  have F : dist (critical j a) (critical i a) ≤ ε/4*‖critical k c‖ := by
    rcases lt_trichotomy i j with l|rfl|l
    · exact L₀ _ _ l J le_rfl Q₁ N
    · rw [dist_self]; positivity
    rw [dist_comm]
    exact L₀ _ _ l I l.le Q₂ (by rwa [dist_comm])
  refine ⟨Q₂,?_⟩
  rw [← dist_eq_norm] at E ⊢
  linarith only [E,N,F,mul_le_mul_of_nonneg_right B K,
    dist_triangle_right (critical i a) (critical i c) (critical j a),
    dist_triangle_left (critical j a) (critical i c) (critical j c),
    dist_comm (critical j a) (critical i a),dist_comm (critical i c) (critical j c),
    dist_comm (critical i c) (critical j a),dist_comm (critical j c) (critical j a)]
end Still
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
