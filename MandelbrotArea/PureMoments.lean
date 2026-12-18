module

public import MandelbrotArea.NormalizerLoss
public import MandelbrotArea.OrdinaryBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transfer of logarithmic moments

Every selected site has total reciprocal weight at least
pi to the fourth divided by 16384 times its mesh contribution.
Each individual denominator dominates the mesh denominator.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section


open MvPolynomial PolynomialGrid ArithmeticTerm OrdinaryZeta
open PositiveZeta (cost)
variable {ι : Type} [Fintype ι]
variable {p : MvPolynomial ι ℤ} {i : ι} {k : ℕ}

public lemma raw_sites {m : ℕ} {q : MvPolynomial (Fin 3 ⊕ Fin m) ℤ} {d : ℕ → ℕ}
    (h : Codes q d) :
    ∃ X : Site d → (Fin 3 ⊕ Fin m → ℕ), Injective X ∧
      ∀ j, evalZ q (X j) = 0 ∧ X j (.inl 2)+1 = 4^(j.1+1) := by
  let T (j : Site d) : Fin 3 → ℕ := ![j.1,j.2.val,4^(j.1+1)-1]
  have u (j : Site d) : Slots d (T j) :=
    ⟨j.2.isLt,Nat.sub_add_cancel (show 1 ≤ 4^(j.1+1) by exact Nat.one_le_pow _ _ (by decide))⟩
  choose w v using fun j ↦ (h (T j)).1.mp (u j)
  refine ⟨fun j ↦ Sum.elim (T j) (w j),?_,fun j ↦ ⟨v j,(u j).2⟩⟩
  rintro ⟨j,b⟩ ⟨k,c⟩ e
  have t : j=k := congrFun e (.inl 0)
  subst k
  have a : b=c := Fin.ext (congrFun e (.inl 1))
  subst c
  rfl

@[expose] public def price : ℝ := unit^2 * factorJ
public lemma price_pos : 0 < price := by rw [price,normalized]; positivity

public lemma run_ge {b r : ℤ} (a : 0 < b) (v : 0 < r) (q : Ten) :
    (b:ℝ) ≤ run factorJ 0 b r q := by
  have h := ratio_pos (mode_pos factor_pos a v)
  have l : b ≤ low factorJ b r := by
    unfold low
    exact (le_mul_of_one_le_right a.le (show 1 ≤ r by omega)).trans
      (le_mul_of_one_le_right (by positivity) (show 1 ≤ ratio (mode factorJ b r) by omega))
  have g : b ≤ fee 0 (high factorJ b r) (low factorJ b r) := by
    simp only [fee,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    omega
  unfold run
  dsimp only
  refine (show (b:ℝ) ≤ (fee 0 (high factorJ b r) (low factorJ b r):ℤ)
    by exact_mod_cast g).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by exact_mod_cast a.le.trans g)
    (one_le_mul_of_one_le_of_one_le (block_ge _ _ _) (block_ge _ _ _))

public lemma charge_lower {n : ℕ} {x : ι → ℕ} (a : evalZ p x = 0)
    (b : x i+1 = 4^(n+1))
    (s : Summable (fun q ↦ logWeight (polynomial factorJ p i) k (split.symm (x,q)))) :
    (n:ℝ)^k * (price/4^(n+1)) ≤
      ∑' q, logWeight (polynomial factorJ p i) k (split.symm (x,q)) := by
  have m : (x i:ℝ) + 1 = 4^(n+1) := by exact_mod_cast b
  have t := each p i factor_pos x
  rw [PolynomialGrid.weight,a,ite_eq_left rfl,m] at t
  refine le_trans (b := (n:ℝ)^k * (price * (1/(quota x:ℝ) + 1/4^(n+1)))) ?_
    (hasSum_le ?_ (t.mul_left _) s.hasSum)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_eq_mul_one_div price]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (one_div_nonneg.mpr (Int.cast_pos.mpr (quota_pos _)).le)) price_pos.le
  intro q
  have u : (4:ℝ)^(n+1) ≤ evalZ (polynomial factorJ p i) (split.symm (x,q)) := by
    rw [at_site,a,← m]
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
      run_ge (by positivity : 0 < (x i:ℤ)+1) (quota_pos x) q
  have l : (1:ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have r := Real.log_le_log (by positivity) u
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at r
  have e : (n:ℝ) ≤ Real.log (evalZ (polynomial factorJ p i) (split.symm (x,q)):ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e _)
    (one_div_nonneg.mpr (le_trans (by positivity) u))

variable {d : ℕ → ℕ} (D : Data d)

public theorem divergence (h : Summable (jump d)) (a : ¬Summable (momentCost d k)) :
    ¬Summable (cost (P factorJ D) k 1) := by
  intro s
  obtain ⟨X,j,t⟩ := raw_sites D.spec
  let w : Site d × Ten → (Fin 3 ⊕ Fin D.m) ⊕ Fin 10 → ℕ :=
    fun u ↦ split.symm (X u.1,u.2)
  have g : Injective w := by
    rintro ⟨i,x⟩ ⟨m,y⟩ e
    have r : (X i,x) = (X m,y) := split.symm.injective e
    exact Prod.ext (j (Prod.mk.inj r).1) (Prod.mk.inj r).2
  have v := (log_sum (admissible factor_pos D h) s).comp_injective g
  have b : Summable (fun i : Site d ↦ (i.1:ℝ)^k * (price/4^(i.1+1))) :=
    v.prod.of_nonneg_of_le (fun _ ↦ by have := price_pos; positivity)
      (fun i ↦ charge_lower (t i).1 (t i).2 (v.prod_factor i))
  apply a
  refine (b.sigma.div_const price).congr fun n ↦ ?_
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    momentCost,jump]
  have := price_pos
  field_simp

end
end MandelbrotArea.PureZeta
