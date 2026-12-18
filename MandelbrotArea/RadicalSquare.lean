module

public import MandelbrotArea.RadicalTuran
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Detecting the critical ratio by the signs of the radicands
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

public theorem all_factors_iff (p : Hit a q) (h : 0 < s) (u : s ≤ 1) :
    (∀ i < q, 0 < factor (word a q) i s) ↔ s < coord a := by
  refine ⟨fun k ↦ ?_,fun e i l ↦ factor_pos p ⟨h.le,e⟩ l⟩
  have e : valid (word a q) q (par s) := by
    intro i l
    have v := k i l
    rwa [factor_eq h,mul_pos_iff_of_pos_left (by positivity),sub_pos] at v
  have b := p.pos
  have g : q-1 < q := by omega
  by_contra! f
  rcases f.eq_or_lt with rfl|f
  · have m := e _ g
    rw [par_coord (nonpositive p),(center p).2] at m
    exact (lt_irrefl _ m)
  · have m := par_inc (coord_pos (nonpositive p)) f u
    rw [par_coord (nonpositive p)] at m
    have y := left (word_signs _ _) (n:=q-1) (fun i l ↦ e _ (l.trans g)) (e _ g).le m
    rwa [(center p).2,lt_self_iff_false] at y

public lemma factor_test (p : Hit a q) (hu : 0 < u) (hv : 4*u ≤ b) :
    (∀ i < q, 0 < factor (word a q) i (4*u/b)) ↔ 4*β a*u < b := by
  have v : 0 < b := by linarith
  rw [all_factors_iff p (by positivity) ((div_le_one v).mpr hv),coord,← one_div,
    div_lt_div_iff₀ v (beta_pos (nonpositive p)),one_mul]
  ring_nf

@[expose] public def numerator (D u v x : ℤ) := D * (D * (v - 4*u) + 4*u*x)

public lemma numerator_cast {D u v x : ℤ} (d : 0 < D) (e : 0 < v) :
    (numerator D u v x:ℝ) = (D:ℝ)^2*(v:ℝ)*
      (1-4*(u:ℝ)/(v:ℝ)+(4*(u:ℝ)/(v:ℝ))*((x:ℝ)/(D:ℝ))) := by
  have pd : 0 < (D:ℝ) := by exact_mod_cast d
  have pv : 0 < (v:ℝ) := by exact_mod_cast e
  simp only [numerator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  field_simp

public lemma sqrt_bounds {D u v x y l h : ℤ} {z : ℝ}
    (d : 0 < D) (w : 0 < u) (e : 0 < v)
    (b : (x:ℝ)/(D:ℝ) ≤ z) (c : z ≤ (y:ℝ)/(D:ℝ))
    (o : 0 < numerator D u v x) (a : l^2*v ≤ numerator D u v x)
    (g : 0 ≤ h) (k : numerator D u v y ≤ h^2*v) :
    let s := 4*(u:ℝ)/(v:ℝ)
    0 < 1-s+s*z ∧ (l:ℝ)/(D:ℝ) ≤ √(1-s+s*z) ∧ √(1-s+s*z) ≤ (h:ℝ)/(D:ℝ) := by
  have pd : 0 < (D:ℝ) := by exact_mod_cast d
  have pv : 0 < (v:ℝ) := by exact_mod_cast e
  have pu : 0 < (u:ℝ) := by exact_mod_cast w
  have ph : 0 ≤ (h:ℝ) := by exact_mod_cast g
  have a' : (l:ℝ)^2*(v:ℝ) ≤ (numerator D u v x:ℝ) := by exact_mod_cast a
  have k' : (numerator D u v y:ℝ) ≤ (h:ℝ)^2*(v:ℝ) := by exact_mod_cast k
  have o' : 0 < (numerator D u v x:ℝ) := by exact_mod_cast o
  rw [numerator_cast d e] at o'
  simp only [numerator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] at a' k'
  let s := 4*(u:ℝ)/(v:ℝ)
  have ps : 0 < s := by unfold s; positivity
  have lo := add_le_add_right (mul_le_mul_of_nonneg_left b ps.le) (1-s)
  have hi := add_le_add_right (mul_le_mul_of_nonneg_left c ps.le) (1-s)
  have m : 0 < 1-s+s*z := (pos_of_mul_pos_right o' (by positivity)).trans_le lo
  refine ⟨m,Real.le_sqrt_of_sq_le ((le_trans ?_ lo)),
    (Real.sqrt_le_iff.mpr ⟨by positivity,hi.trans ?_⟩)⟩
  · unfold s
    field_simp
    linarith only [a']
  · unfold s
    field_simp
    linarith only [k']

end Radical

end
end MandelbrotArea.Rigidity.Segment
