module

public import MandelbrotArea.SurgeryInnerBridgeRate
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Transferring the slope floor to a thickened corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

public theorem tube_product (k : 1 ≤ K) (p : 0 < η) (u : η ≤ 1) (a : 0 < ι) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c x z y : ℂ} {n : ℕ} {d M : ℝ},
      0 < d → (∀ i k, i+k < n → ι*d*M ≤ ‖critical k c‖^2*‖dyn c i‖) →
      0 < M → M ≤ ‖deriv ((quad c)^[n]) x‖ →
      z ∈ Tube x {r | Earlier c n r} K η d → y ∈ closedBall z (η/2*d) →
      M ≤ L * ‖deriv ((quad c)^[n]) y‖ := by
  let b := min ι (η/2)
  have t : 0 < b := lt_min a (half_pos p)
  let T := (K+1)/b
  have v : 1 ≤ T := (one_le_div t).mpr
    ((min_le_right _ _).trans (by linarith only [u,k]))
  have o := one_pos.trans_le v
  refine ⟨10^13*T^3,by positivity,?_⟩
  intro c x z y n d M H V P B w e
  have j := expand_tube H u w e
  have h : Site c x y n T (b*d) M := by
    refine ⟨v,mul_pos t H,?_,?_,P,B,?_⟩
    · rw [dist_comm,← mul_assoc,show T*b=K+1 by exact div_mul_cancel₀ _ t.ne']
      exact j.1
    · intro i l
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) H.le).trans
        (j.2 _ l)
    intro i k l
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) H.le) P.le).trans (V _ _ l)
  exact h.rate

public lemma widen (t : 0 < M)
    (h : ∀ i ≤ n, M ≤ ‖dyn c i‖) (v : ∀ i < n, ι*d ≤ ‖critical i c‖^2)
    (i k : ℕ) (l : i+k < n) :
    ι*d*M ≤ ‖critical k c‖^2*‖dyn c i‖ :=
  mul_le_mul (v _ (by omega)) (h _ (by omega)) t.le (sq_nonneg _)

public theorem tube (k : 1 ≤ K) (p : 0 < η) (u : η ≤ 1) (a : 0 < ι) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c x z y : ℂ} {n : ℕ} {d M : ℝ},
      0 < d → (∀ i < n, ι*d ≤ ‖critical i c‖^2) →
      0 < M → M ≤ ‖deriv ((quad c)^[n]) x‖ → (∀ i ≤ n, M ≤ ‖dyn c i‖) →
      z ∈ Tube x {r | Earlier c n r} K η d → y ∈ closedBall z (η/2*d) →
      M ≤ L * ‖deriv ((quad c)^[n]) y‖ := by
  obtain ⟨L,t,h⟩ := tube_product k p u a
  refine ⟨L,t,?_⟩
  intro c x z y n d M H V P B U
  exact h H (widen P U V) P B

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
