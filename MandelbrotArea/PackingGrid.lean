module

public import MandelbrotArea.LoadDrop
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A fixed subdivision for the packing estimate
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


namespace Packing

variable {I J : Finset ℕ}

public abbrev Index := Fin 64 × Fin 64

@[expose] public def squares (c : ℂ) (R : ℝ) :=
  {z : ℂ | z.re ∈ Icc c.re (c.re+R) ∧ z.im ∈ Icc c.im (c.im+R)}

@[expose] public def part (c : ℂ) (R : ℝ) (j : Index) : ℂ :=
  ⟨c.re + j.1.val*(R/64), c.im + j.2.val*(R/64)⟩

@[expose] public def extreme : Finset (Fin 64) := {0,63}
@[expose] public def corners := extreme ×ˢ extreme

public lemma grid_card : (Finset.univ : Finset Index).card = 4096 := by
  simp [Fintype.card_prod]

public lemma corners_card : corners.card = 4 := by
  have a : extreme.card = 2 := by simp [extreme]
  rw [corners,Finset.card_product,a]

public lemma choose_part (h : 0 < R) (v : a ∈ Icc b (b+R)) :
    ∃ j : Fin 64, a ∈ Icc (b+j.val*(R/64)) (b+j.val*(R/64)+R/64) := by
  have r : 0 < R/64 := by positivity
  let u := (a-b)/(R/64)
  have p : 0 ≤ u := div_nonneg (sub_nonneg.mpr v.1) r.le
  by_cases l : ⌊u⌋₊ < 64
  · have s := (le_div_iff₀ r).mp (Nat.floor_le p)
    have t := (div_lt_iff₀ r).mp (Nat.lt_floor_add_one u)
    exact ⟨⟨_,l⟩,by dsimp; unfold u at *; constructor <;> linarith⟩
  have q : (64:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast le_of_not_gt l
  have s := (le_div_iff₀ r).mp (q.trans (Nat.floor_le p))
  refine ⟨63,?_⟩
  change a ∈ Icc (b+(63:ℕ)*(R/64)) (b+(63:ℕ)*(R/64)+R/64)
  push_cast
  constructor <;> linarith [v.2]

public lemma subdivide (h : 0 < R) (m : z ∈ squares c R) :
    ∃ j, z ∈ squares (part c R j) (R/64) := by
  obtain ⟨i,a⟩ := choose_part h m.1
  obtain ⟨j,b⟩ := choose_part h m.2
  exact ⟨⟨i,j⟩,a,b⟩

public lemma small_diam (a : x ∈ squares c R) (b : y ∈ squares c R) :
    dist x y ≤ 3*R/2 := by
  have r : 0 ≤ R := by linarith [a.1.1,a.1.2]
  have p : |x.re-y.re| ≤ R := abs_le.mpr
    ⟨by linarith [a.1.1,b.1.2],by linarith [b.1.1,a.1.2]⟩
  have t : |x.im-y.im| ≤ R := abs_le.mpr
    ⟨by linarith [a.2.1,b.2.2],by linarith [b.2.1,a.2.2]⟩
  have e := pow_le_pow_left₀ (abs_nonneg _) p 2
  have d := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at e d
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith

end Packing

end
end MandelbrotArea.Univalent
