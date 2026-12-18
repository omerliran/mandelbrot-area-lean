module

public import MandelbrotArea.SurgeryLocalProductRate
public import MandelbrotArea.RimReturnGapLocalInject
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
# Local derivative control along a tube clear of earlier roots
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LocalProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking

public theorem tube (k : 1 ≤ K) (p : 0 < η) (u : η ≤ 1) (a : 0 < ι) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c x z y : ℂ} {n : ℕ} {d M T : ℝ},
      c ∉ attracting → 0 < d → Allowed c ((quad c)^[n] x) n (ι*d*M) T →
      dist ((quad c)^[n] y) ((quad c)^[n] x) + d*M ≤ T →
      0 < M → M ≤ ‖deriv ((quad c)^[n]) x‖ →
      z ∈ Tube x {r | Earlier c n r} K η d → y ∈ closedBall z (η/2*d) →
      M ≤ L * ‖deriv ((quad c)^[n]) y‖ := by
  let b := min ι (η/2)
  have t : 0 < b := lt_min a (half_pos p)
  let C := (K+1)/b
  have v : 1 ≤ C := (one_le_div t).mpr
    ((min_le_right _ _).trans (by linarith only [u,k]))
  have o := one_pos.trans_le v
  refine ⟨10^15*C^3,by positivity,?_⟩
  intro c x z y n d M T s H V E P B w e
  have j := expand_tube H u w e
  have h : LocalSite c x y ((quad c)^[n] x) n C (b*d) M T := by
    refine ⟨s,v,mul_pos t H,?_,?_,P,B,?_,?_⟩
    · rw [dist_comm,← mul_assoc,show C*b=K+1 by exact div_mul_cancel₀ _ t.ne']
      exact j.1
    · intro i l
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) H.le).trans
        (j.2 _ l)
    · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left H.le ((min_le_right _ _).trans (by linarith only [u]))) P.le)) E
    intro i k l r
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) H.le) P.le).trans (V _ _ l r)
  exact h.rate

end LocalProduct

end
end MandelbrotArea.Periods.Surgery
