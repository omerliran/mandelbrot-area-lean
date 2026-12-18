module

public import MandelbrotArea.SurgeryTwoScalePath
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Controlling the price on a fixed fraction of the free annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TwoScale

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def toll (c : ℂ) (n : ℕ) (H : ↑components) (R : ℝ) :=
  burden c n 1 R * (1+Real.log (R/reach n H))

namespace Path
variable (P₀ : Path c n H R T)
include P₀

public lemma prefix_data :
    ∃ C, Prefix.Data c n H C R T (Strip.weight c n R) := by
  obtain ⟨i,_,v⟩ := (Finset.range (n+1)).exists_min_image (fun i ↦ ‖dyn c i‖)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let C := max 1 (‖dyn c n‖/‖dyn c i‖)
  refine ⟨C,P₀.support,le_max_left _ _,?_,P₀.nearest.1,P₀.large,P₀.margin⟩
  intro j h
  have a : ‖dyn c n‖/‖dyn c i‖ ≤ C := le_max_right _ _
  have b : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  exact ((div_le_iff₀ (norm_pos_iff.mpr (no_short_of_out P₀.outside i).nonzero)).mp a).trans
    (mul_le_mul_of_nonneg_left (v j (Finset.mem_range.mpr (Nat.lt_succ_of_le h))) b)

public lemma positive : 0 < reach n H := (chosen P₀.nearest.1).1

public lemma log_nonneg : 0 ≤ Real.log (R/reach n H) :=
  Real.log_nonneg ((one_le_div P₀.positive).mpr (P₀.distance.trans P₀.closer.le))

omit P₀ in
public lemma count_le (c : ℂ) (n : ℕ) (R : ℝ) : Strip.weight c n R ≤ burden c n 1 R := by
  have j := Real.log_nonneg (one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n:=3))
  rw [burden,mul_one]
  linarith only [j]

public lemma age_le : times n H ≤ burden c n 1 R :=
  (Strip.single (Circuit.mem_near.mpr ⟨P₀.nearest.1,P₀.closer.le⟩)).trans (count_le c n R)

public lemma burden_le : burden c n 1 R ≤ toll c n H R :=
  le_mul_of_one_le_right (zero_le_one.trans (Shell.burden_one c n R le_rfl))
    (le_add_of_nonneg_right P₀.log_nonneg)

public lemma toll_pos : 0 < toll c n H R :=
  one_pos.trans_le ((Shell.burden_one c n R le_rfl).trans P₀.burden_le)

public lemma mass_le : Strip.mass c n R ≤ 2*toll c n H R :=
  (Strip.mass_le P₀.outside P₀.nearest P₀.pos P₀.small).trans
    (mul_le_mul_of_nonneg_left ((count_le c n R).trans P₀.burden_le) (by norm_num))

public lemma log_bound :
    Real.log (Strip.price c n R (2*T) (Strip.weight c n R)) ≤ 10^26*T*toll c n H R := by
  have b := Strip.Local.log_price (c:=c) (n:=n) (R:=R) (A:=Strip.weight c n R)
    (le_refl (1:ℝ)) T
  rw [mul_one,Strip.budget] at b
  have w := P₀.burden_le
  have y := P₀.support.large
  rw [burden] at w
  linarith only [w,b,P₀.toll_pos,P₀.mass_le,y,le_mul_of_one_le_left P₀.toll_pos.le P₀.large,
    mul_le_mul_of_nonneg_left ((count_le c n R).trans P₀.burden_le) (zero_le_one.trans P₀.large)]

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
