module

public import MandelbrotArea.SurgeryInnerBridgeMove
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
# A comparison point and the initial derivative minimum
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

public structure Site (c x z : ℂ) (n : ℕ) (K d M : ℝ) : Prop where
  large : 1 ≤ K
  pos : 0 < d
  span : dist x z ≤ K*d
  roots : ∀ y, Earlier c n y → d ≤ dist z y
  slope : 0 < M
  base : M ≤ ‖deriv ((quad c)^[n]) x‖
  floor : ∀ i k, i+k < n → d*M ≤ ‖critical k c‖^2*‖dyn c i‖

namespace Site
variable (h₀ : Site c x z n K d M)
include h₀

public lemma first (l : j < n) (small : ∀ i ≤ j, 128*K*‖(quad c)^[j] z‖ < ‖critical i c‖) :
    d * ‖deriv ((quad c)^[j]) z‖ ≤ 2*‖(quad c)^[j] z‖ ∧
    ‖(quad c)^[j] x‖ ≤ 5*K*‖(quad c)^[j] z‖ ∧
    d * ‖deriv ((quad c)^[j]) x‖ ≤ 4*‖(quad c)^[j] z‖ := by
  have u := one_pos.trans_le h₀.large
  have v := le_mul_of_one_le_left (norm_nonneg ((quad c)^[j] z)) h₀.large
  obtain ⟨k,h,f⟩ := (Finset.range (j+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have t := small k (Nat.le_of_lt_succ (Finset.mem_range.mp h))
  have w : 8*‖(quad c)^[j] z‖ < ‖critical k c‖/2 := by
    linarith only [v,t,norm_nonneg ((quad c)^[j] z)]
  have b : 0 < ‖critical k c‖/2 := lt_of_le_of_lt (by positivity) w
  have F : Backward.Inverse c ((quad c)^[j] z) z j (‖critical k c‖/2) := by
    apply land b rfl
    intro i p
    have e := f i (Finset.mem_range.mpr (by omega))
    have q := dist_triangle (critical i c) ((quad c)^[j] z) 0
    rw [dist_zero_right,dist_zero_right] at q
    linarith only [e,q,w,norm_nonneg ((quad c)^[j] z)]
  obtain ⟨y,g,s⟩ := InnerBridge.zero F w
  have a := (mul_le_mul_of_nonneg_right (h₀.roots _ ⟨_,l,g⟩)
    (norm_nonneg (deriv ((quad c)^[j]) z))).trans s
  have r : dist x z * ‖deriv ((quad c)^[j]) z‖ ≤ 2*K*‖(quad c)^[j] z‖ := by
    linarith only [mul_le_mul_of_nonneg_left a u.le,
      mul_le_mul_of_nonneg_right h₀.span (norm_nonneg (deriv ((quad c)^[j]) z))]
  obtain ⟨q,k⟩ := move (x:=x) F (by linarith only [r,t])
  have e := dist_triangle ((quad c)^[j] x) ((quad c)^[j] z) 0
  rw [dist_zero_right,dist_zero_right] at e
  exact ⟨a,by linarith only [e,q,r,v],
    by linarith only [a,mul_le_mul_of_nonneg_left k h₀.pos.le]⟩

end Site

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
