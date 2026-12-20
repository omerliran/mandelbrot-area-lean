module

public import MandelbrotArea.RimReturnPlaneSeparatorTradeFree
public import MandelbrotArea.RimReturnPlaneSeparatorTrace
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
# Growth along a preimage near a weak visit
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

/-- A center gives an actual preimage very near the weak visit.
Even its derivative, raised to the indicated power, must more than
compensate for the small dynamical derivative at the visit. -/
public theorem expensive_trace (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < α) (q : α < 1) (u : 0 < ε)
    (n₁ : 2*(1+α)^2 < (N:ℝ)*(1-α)^2) (K₁ : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, ∀ {i h : ℕ} {a : ℂ}, Shielded c k B →
      i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
      0 < h → h ≤ k+1 → a ∈ closedBall c (α*proximity c k) → critical (i+h) a = 0 →
      ∃ x, (quad c)^[h] x = 0 ∧ dist x (critical i c) < ε*‖critical k c‖ ∧
        K₁ < ‖dyn c (i+1)‖*‖mulAt c x h‖^N := by
  have t₀ := one_pos.trans_le t
  let τ := ε/2/(T+1)
  have v : 0 < τ := by unfold τ;positivity
  obtain ⟨η,g,Q⟩ := pulls_close (2*α/(1-α)) v
  obtain ⟨D,D₀,F⟩ := follow s f b p q g
  let d := min D (min 1 (ε/2))
  have r : 0 < d := by unfold d;positivity
  have j : d ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have l : d ≤ ε/2 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨K,H,G⟩ := weak_zeros s b t r
  obtain ⟨θ,o,V⟩ := G 1
  refine ⟨θ,o,?_⟩
  filter_upwards [F (show 1 ≤ T+1 by linarith only [t]) (one_pos.trans_le H),
    Compensation.free s f b (show 1 ≤ T+ε by linarith only [t,u]) p q n₁ K₁] with k A D₁
  intro i h a y I W E P U M J
  obtain ⟨m,n,_,z,B₀,L,N₀⟩ := V y I W E
  have R := norm_nonneg (critical k c)
  have C : ‖z‖ ≤ (T+1)*‖critical k c‖ := by
    rw [dist_eq_norm] at L
    linarith only [L,W,norm_sub_norm_le z (critical i c),mul_le_mul_of_nonneg_right j R]
  obtain ⟨Z,X,Z₀,S⟩ := A y (Nat.succ_pos _) (n.trans I) B₀ N₀ C
  have S₀ := S _ I (L.le.trans (mul_le_mul_of_nonneg_right (min_le_left ..) R)) _ M
  have B₁ := slice_core s k q
  rw [one_mul] at B₁
  have O := gap_clear c k
  rw [← critical_split] at J
  obtain ⟨Y,Y₁,Y₀⟩ := Punctures.extend O (B₁.inside M) U J
  rw [← Y₀] at S₀
  have R₁ := proximity_pos s.exceptional_mem.2 k
  have K₀ := Q O Y₁ X U (by omega) P (Nat.succ_pos _) B₁ (mul_pos p R₁).le M S₀
  rw [Z₀] at K₀
  have a₁ : τ*‖z‖ ≤ ε/2*‖critical k c‖ := by
    apply (mul_le_mul_of_nonneg_left C v.le).trans
    rw [← mul_assoc,show τ*(T+1) = ε/2 from div_mul_cancel₀ _ (by positivity)]
  have L₀ : dist (Y c) (critical i c) < ε*‖critical k c‖ := by
    linarith only [dist_triangle_left (Y c) (critical i c) z,K₀,a₁,L,
      mul_le_mul_of_nonneg_right l R]
  refine ⟨Y c,Y₁.ends c (mem_ball_self R₁),L₀,?_⟩
  by_contra! h₀
  refine D₁ y I (W.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right u.le) R))
    P U Y₁ ?_ h₀ _ M Y₀.symm
  rw [dist_eq_norm] at L₀
  linarith only [L₀,W,norm_sub_norm_le (Y c) (critical i c)]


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
