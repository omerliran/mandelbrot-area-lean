module

public import MandelbrotArea.PhysicalChain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform derivative floor from a path avoiding other landings

The endpoint clears all later marks by a fixed fraction of the
normalizing distance. An inverse through the initial vertex has to
miss at least one other preimage at exactly that distance.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

public lemma Landing.final_separation (h : Landing c x n)
    (k : Guard c n R q c) (l : i < n) :
    R ≤ ‖(quad c)^[i] x‖^2 := by
  have t : (quad c)^[n-(i+1)] ((quad c)^[i+1] x) = 0 := by
    rw [← iterate_add_apply,Nat.sub_add_cancel l,h.zero]
  by_contra! d
  have b : (quad c)^[i+1] x ∈ ball c R := by
    rwa [mem_ball,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  exact k.avoid _ (show n-(i+1)<n by omega) _ b t

@[expose] public def fee (q m l : ℕ) := 4 * scale m * (lengthCost q 1 l)^3

public theorem fee_pos (q m l : ℕ) : 0 < fee q m l := by
  have a := scale_pos m
  have b := one_pos.trans_le (lengthCost_one (q:=q) le_rfl l)
  unfold fee
  positivity

public theorem Landing.floor (h : Landing c x n) (u : Labels S c x v n q)
    (d : Route S c m l w) (e : x + v*w = c) (k : i < n) :
    1 ≤ fee q m l * ‖critical i c‖ * ‖dyn c n‖ := by
  let K := lengthCost q 1 l
  have a := u.convert d e
  have b := norm_pos_iff.mpr u.nonzero
  have p := unit_pos m
  obtain ⟨g,r⟩ := h.chain (mul_pos b p) a h.start
  obtain ⟨j,y,f⟩ := (Finset.range n).exists_min_image (fun j ↦ ‖critical j c‖)
    ⟨i,Finset.mem_range.mpr k⟩
  have s := Finset.mem_range.mp y
  have t : ‖(quad c)^[j] x‖ ≤ K * ‖critical j c‖ := by
    rw [critical_eq]
    exact r j s
  have posK : 0 < K := one_pos.trans_le (lengthCost_one (q:=q) le_rfl _)
  have o : 0 < ‖critical j c‖ :=
    pos_of_mul_pos_right ((norm_pos_iff.mpr (h.earlier s)).trans_le t) posK.le
  obtain ⟨j',l',m'⟩ := u.one
  have v' := h.neighbor m' l' u.nonzero o (fun _ l ↦ f _ (Finset.mem_range.mpr l))
  have w := (h.final_separation a.last s).trans (pow_le_pow_left₀ (norm_nonneg _) t 2)
  rw [unit,← mul_div_assoc,mul_one,div_le_iff₀ (scale_pos m)] at w
  change ‖mulAt c x n‖ ≤ K*‖dyn c n‖ at g
  have j₀ : 1 ≤ fee q m l * ‖critical j c‖ * ‖dyn c n‖ := by
    apply le_of_mul_le_mul_left _ o
    change _ ≤ ‖critical j c‖*(4*scale m*K^3 * ‖critical j c‖ * ‖dyn c n‖)
    linarith only [v',mul_le_mul g w b.le (by positivity)]
  exact j₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (f _ (Finset.mem_range.mpr k)) (fee_pos _ _ _).le) (norm_nonneg _))

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
