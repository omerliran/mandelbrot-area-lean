module

public import MandelbrotArea.ContactCapacity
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
Circles with a definite margin around a prescribed finite exceptional set.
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

open Schottky
namespace Contacts
variable {h F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

@[expose] public def margin (q : ℕ) := 1/(16*((q:ℝ)+1))

public lemma margin_pos (q : ℕ) : 0 < margin q := by unfold margin; positivity
public lemma margin_le (q : ℕ) : margin q ≤ 1 := by
  rw [margin,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) q]

public theorem circles (e : I.card ≤ q) (a : ℂ) (d : ℝ) (p : 0 < D) :
    ∃ r : ℝ, d < r ∧ r ≤ d+D/2 ∧
      ∀ y ∈ sphere a r, ∀ z ∈ I, margin q * D ≤ dist y z := by
  classical
  let E := margin q * D
  have o : 0 < E := mul_pos (margin_pos q) p
  let R (i : Fin (q+1)) := d+4*((i.val:ℝ)+1)*E
  by_contra! h
  have b (i : Fin (q+1)) : R i ≤ d+D/2 := by
    have v : (i.val:ℝ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have k : 4*((q:ℝ)+1)*E = D/4 := by
      unfold E margin
      field_simp
      ring
    unfold R
    linarith only [k,p,mul_le_mul_of_nonneg_right v o.le]
  have t (i : Fin (q+1)) : ∃ z : ↥I, |dist z.val a - R i| < E := by
    obtain ⟨y,u,z,v,w⟩ := h (R i) (by unfold R; exact lt_add_of_pos_right d (by positivity)) (b i)
    refine ⟨⟨z,v⟩,?_⟩
    rw [← mem_sphere.mp u]
    exact (abs_dist_sub_le z y a).trans_lt ((dist_comm _ _).trans_lt w)
  choose f s using t
  obtain ⟨i,j,k,l⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin,Fintype.card_coe]; omega)
  have m (i j : Fin (q+1)) (u : i < j) (v : f i = f j) : False := by
    have z : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from u)
    have t := (abs_lt.mp (s i)).2
    rw [v] at t
    have w := (abs_lt.mp (s j)).1
    unfold R at t w
    linarith only [w,t,mul_le_mul_of_nonneg_right z o.le,o]
  exact (lt_or_gt_of_ne k).elim (fun u ↦ m i j u l) (fun u ↦ m j i u l.symm)

public lemma touch (w : x ≠ y) (l : dist x y < r) :
    ∃ z ∈ sphere y r, dist z x = r-dist x y := by
  have p := dist_pos.mpr w
  let t := r/dist x y
  have b : 1 < t := (one_lt_div p).mpr l
  have e : t * dist x y = r := div_mul_cancel₀ _ p.ne'
  refine ⟨AffineMap.lineMap y x t,?_,?_⟩
  · rw [mem_sphere,dist_lineMap_left,Real.norm_of_nonneg (by linarith : 0 ≤ t),dist_comm,e]
  rw [dist_lineMap_right,Real.norm_of_nonpos (by linarith : 1-t ≤ 0),dist_comm y x]
  linarith only [e]

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
