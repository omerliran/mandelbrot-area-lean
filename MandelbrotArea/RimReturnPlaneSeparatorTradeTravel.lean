module

public import MandelbrotArea.RimReturnPlaneSeparatorSlopeFloor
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
# A bound on the product of the initial and final derivatives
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

namespace Compensation
open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model model_analytic)
open Real (log)

public lemma last_comparable (b : 1 ≤ B) (t : 1 ≤ T) (h : Shielded c k B)
    (m₀ : m ≤ k+1) (z₀ : (quad c)^[m] z = 0) (g : ‖z‖ ≤ T*‖critical k c‖) :
    Ramified.comparable c z m (T*B) := by
  intro j l
  let w := (quad c)^[j] z
  have A : (quad c)^[m-j-1] (quad c w) = 0 := by
    rw [← iterate_succ_apply (quad c) (m-j-1) w,show (m-j-1).succ = m-j by omega]
    unfold w
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le,z₀]
  have Q := h _ (by omega) _ A
  rw [root_distance] at Q
  have U : ‖critical k c‖ ≤ B*‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact Q.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ b (by decide : 2 ≠ 0)) (sq_nonneg _))
  rw [mul_assoc]
  exact g.trans (mul_le_mul_of_nonneg_left U (zero_le_one.trans t))

public lemma size (c : ℂ) (i : ℕ) : ‖dyn c (i+1)‖ = 2*‖model i c‖ := by
  rw [dyn_succ,model,norm_mul,norm_mul,Complex.norm_two,norm_mul]
  ring

public theorem travel (s₀ : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < β) (q : β < 1) (v : 0 ≤ s) (u : s < 1)
    (n : 2*(1+s)^2 ≤ (N:ℝ)*(1-s)^2) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {k i j : ℕ} {Z : ℂ → ℂ},
      Shielded c k B → i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < j → j ≤ k+1 → Schottky.Pull c (proximity c k) j Z →
      ‖Z c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖*‖mulAt c (Z c) j‖^N ≤ K →
      ∀ a ∈ closedBall c (s*(β*proximity c k)),
        ‖dyn a (i+1)‖*‖mulAt a (Z a) j‖^2 ≤ M := by
  obtain ⟨A,A₀,H⟩ := slope_floor q (one_le_mul_of_one_le_of_one_le t b)
  let M := 1 + max 0 (max (freeCost (2/(1-β)) (T^2*B)) (A^N*K))
  have m : 0 < M := by unfold M;positivity
  have a₀ := one_pos.trans_le A₀
  refine ⟨2*M,by positivity,?_⟩
  intro k i j Z h l w e o W D P a Y
  have R := proximity_pos s₀.exceptional_mem.2 k
  have S := last_comparable b t h o (W.ends _ (mem_ball_self R)) D
  have I := H s₀.exceptional_mem.2 R e W S
  have Q : ‖Moment.point c k i‖ ≤ T := by
    rwa [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s₀.no_center k))]
  have V : ball c (β*proximity c k) ⊆ ball c (proximity c k) :=
    ball_subset_ball (mul_le_of_le_one_left R.le q.le)
  have U (x) (u : x ∈ ball c (β*proximity c k)) : model i x ≠ 0 :=
    model_clear (gap_clear _ _) (V u) l
  have G (x) (u : x ∈ ball c (β*proximity c k)) : ‖model i x‖ < M := by
    apply (model_cost s₀ b t h l Q p q u).trans_lt
    exact lt_add_of_pos_of_le one_pos ((le_max_left ..).trans (le_max_right ..))
  have E : ‖model i c‖*(A*‖mulAt c (Z c) j‖)^N ≤ M := by
    rw [size] at P
    rw [mul_pow]
    apply le_trans _ (le_add_of_nonneg_of_le zero_le_one
      ((le_max_right (freeCost (2/(1-β)) (T^2*B)) (A^N*K)).trans (le_max_right ..)))
    calc
      _ = A^N*(‖model i c‖*‖mulAt c (Z c) j‖^N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
          (show (1:ℝ) ≤ 2 by norm_num)) (by positivity)) P) (by positivity)
  have X := product (mul_pos p R) v u n (fun x _ ↦ model_analytic _ x) U G
    ((Ramified.regular_slope W).mono V) a₀ I E Y
  change ‖model i a‖ * (A*‖mulAt a (Z a) j‖)^2 ≤ M at X
  rw [size,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) A₀) _) (norm_nonneg _)) X) (by norm_num)

end Compensation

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
