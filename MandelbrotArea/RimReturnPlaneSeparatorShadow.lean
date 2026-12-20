module

public import MandelbrotArea.RimReturnPlaneSeparatorFollow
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
# Parameter rigidity from a weak visit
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

public lemma close_quotient (u : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y z : ℂ, dist (z/x) 1 ≤ η → dist (z/y) 1 ≤ η →
      dist 1 (y/x) < ε := by
  have H : ContinuousAt (fun a : ℂ × ℂ ↦ a.1/a.2) (1,1) :=
    continuousAt_fst.div continuousAt_snd one_ne_zero
  obtain ⟨r,p,F⟩ := Metric.continuousAt_iff.mp H ε u
  refine ⟨min (r/2) (1/2),by positivity,?_⟩
  intro x y z X Y
  have n : z ≠ 0 := by
    intro h
    simp [h] at X
    linarith only [X,min_le_right (r/2) ((1:ℝ)/2)]
  have G := F (x:=(z/x,z/y)) (by
    rw [Prod.dist_eq]
    exact (max_le X Y).trans_lt ((min_le_left ..).trans_lt (half_lt_self p)))
  change dist (z/x / (z/y)) (1/1) < ε at G
  rw [div_one,div_div_div_comm,div_self n,one_div,inv_div,dist_comm] at G
  exact G

public theorem shadow (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∃ d θ : ℝ, 0 < d ∧ 0 < θ ∧
      ∀ᶠ k : ℕ in atTop, ∀ {i j : ℕ}, Shielded c k B → i ≤ k → j ≤ k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
        dist (critical j c) (critical i c) ≤ d*‖critical k c‖ →
        ∀ a ∈ closedBall c (α*proximity c k), dist 1 (critical j a / critical i a) < ε := by
  obtain ⟨η,g,Q⟩ := close_quotient u
  obtain ⟨D,D₀,F⟩ := follow s f b p q g
  let d := min 1 (D/2)
  have r : 0 < d := by unfold d;positivity
  have v : d ≤ D/2 := min_le_right ..
  obtain ⟨K,H,G⟩ := weak_zeros s b t r
  obtain ⟨θ,o,Y⟩ := G 1
  refine ⟨d,θ,r,o,?_⟩
  filter_upwards [F (show 1 ≤ T+1 by linarith only [t]) (one_pos.trans_le H)] with k A
  intro i j h I J W V E
  obtain ⟨m,l,_,z,R,L,N⟩ := Y h I W V
  have P := norm_nonneg (critical k c)
  have C : ‖z‖ ≤ (T+1)*‖critical k c‖ := by
    rw [dist_eq_norm] at L
    linarith only [L,W,norm_sub_norm_le z (critical i c),
      mul_le_mul_of_nonneg_right (show d ≤ 1 from min_le_left ..) P]
  obtain ⟨Z,_,_,B₀⟩ := A h (Nat.succ_pos _) (l.trans I) R N C
  have M := mul_le_mul_of_nonneg_right v P
  intro a y
  refine Q _ _ (Z a) (B₀ _ I ?_ _ y) (B₀ _ J ?_ _ y)
  · linarith only [L,M,mul_pos D₀ (norm_pos_iff.mpr (s.no_center k))]
  · linarith only [dist_triangle_right z (critical j c) (critical i c),L,E,M]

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
