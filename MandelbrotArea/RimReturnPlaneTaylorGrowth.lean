module

public import MandelbrotArea.RimReturnPlaneTaylorData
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
# Automatic growth after polynomial subtraction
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
public lemma power_bound (t₀ : 1 ≤ t) (e : ‖z‖ ≤ t) (b : Fin (N+1) → ℂ) :
    ‖poly b z‖ ≤ (∑ j, ‖b j‖)*t^N := by
  rw [poly,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) e i.val).trans
    (pow_le_pow_right₀ t₀ (Nat.le_of_lt_succ i.isLt))) (norm_nonneg _)

variable {A₂ : ℝ}

/-- The polynomial coefficient estimate supplies one envelope at all
radii, independent of the period or the number of poles. -/
public theorem envelope (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (N : ℕ) (j : 0 < ε) :
    ∃ r R : ℝ, ∃ Λ : ℝ → ℝ, 0 < r ∧ 1 ≤ R ∧
    ∀ {k : ℕ} {F H : ℂ → ℂ} {A X Y W : ℝ}, ‖critical k c‖ < r → Shielded c k B →
      Budget c 0 F X → 0 ≤ X → 0 ≤ Y → Tame c k H N W →
      (∀ z, TestedOn c k R z → ‖zoom (critical k c) F z-H z‖ ≤ Y) →
      X+Y ≤ A → ε*W ≤ A → ∀ T : ℝ, growth c k (k+1) H Λ T A := by
  obtain ⟨R,r,e,p,D⟩ := coefficients s v b N
  let Λ := fun t ↦ majorant N t/ε + R*(1+majorant N R/ε)*t^N
  refine ⟨r,R,Λ,p,e,?_⟩
  intro k F H A X Y W h l m a w u E Q L T t i _ z y
  obtain ⟨d,f⟩ := u.bound
  have K := u.nonnegative
  have P := majorant_pos N e
  have B : ∑ j, ‖d j‖ ≤ R*(X+(Y+majorant N R*W)) := by
    apply D h l m a (by positivity)
    intro x q
    exact (norm_sub_le_norm_sub_add_norm_sub _ (H x) _).trans
      (add_le_add (E x q) (f R e x q))
  have C (t : ℝ) (d : 1 ≤ t) : majorant N t * W ≤ majorant N t/ε*A := by
    rw [div_mul_eq_mul_div,le_div_iff₀ j]
    linarith only [mul_le_mul_of_nonneg_left L (majorant_pos N d).le]
  have V : ∑ j, ‖d j‖ ≤ R*(1+majorant N R/ε)*A := by
    rw [mul_assoc,add_mul,one_mul]
    exact B.trans (mul_le_mul_of_nonneg_left (by linarith only [C R e,Q]) (by linarith))
  have d₀ := window_iff.mp y
  apply (norm_le_norm_sub_add (H z) (poly d z)).trans
  unfold Λ
  rw [add_mul,mul_right_comm _ (t^N) A]
  exact add_le_add ((f t i z d₀).trans (C t i))
    ((power_bound i d₀.2.1 d).trans (mul_le_mul_of_nonneg_right V (by
      have := one_pos.trans_le i
      positivity)))

/-- The Taylor remainder can be given an arbitrarily small coefficient
by fixing the observation window and enlarging the test window. -/
public theorem estimate (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (N : ℕ) (m : 1 ≤ M) (j : 0 < ε) :
    ∃ r R : ℝ, 0 < r ∧ M ≤ R ∧
    ∀ {k : ℕ} {F H : ℂ → ℂ} {X Y W : ℝ}, ‖critical k c‖ < r → Shielded c k B →
      Budget c 0 F X → 0 ≤ X → 0 ≤ Y → Tame c k H N W →
      (∀ z, TestedOn c k R z → ‖zoom (critical k c) F z-H z‖ ≤ Y) →
      ∀ w, TestedOn c k M w → ‖H w‖ ≤ max (R*(X+Y)) (ε*W) := by
  obtain ⟨r,R,Λ,p,q,V⟩ := envelope s v b N j
  obtain ⟨d,D,t,g,U⟩ := Branch.estimate s v b Λ m
  refine ⟨min r d,max R D,lt_min p t,g.trans (le_max_right _ _),?_⟩
  intro k F H X Y W h l T a w u E z y
  by_contra! K
  have I := (le_max_left _ _).trans_lt K
  have Z := (le_max_right _ _).trans_lt K
  have W₀ : X+Y ≤ ‖H z‖ := (le_mul_of_one_le_left (add_nonneg a w)
    (q.trans (le_max_left R D))).trans I.le
  have P := V (h.trans_le (min_le_left _ _)) l T a w u
    (fun z i ↦ E z (extend i q (le_max_left _ _))) W₀ Z.le
  have L := U (h.trans_le (min_le_right _ _)) l T a w
    (fun x i ↦ u.analytic _ (m.trans g) x (window_iff.mp i)) (P D)
    (window_iff.mpr y) le_rfl (fun z i ↦ E z (extend i (m.trans g) (le_max_right _ _)))
  exact I.not_ge (L.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg a w)))

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
