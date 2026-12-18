module

public import MandelbrotArea.JuliaWindows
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Excluding a trapped return from a quadratic-like level

If the image of a level point is periodic before the first
return of the level, the fiber identity makes its very first
image periodic. This contradicts the choice of marked point.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}
variable {k : ℕ}

public lemma periodic_fiber (h : Level c q U V) (a : x ∈ filled ((quad c)^[q]) U)
    (l : i ≤ q) (v : 0 < n) (d : point c (point c x i) n = point c x i) :
    point c (quad c x) n = quad c x := by
  have u (k : ℕ) (t : i ≤ k) : IsPeriodicPt (quad c) n (point c x k) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [point,add_comm,iterate_add_apply]
    exact (show IsPeriodicPt (quad c) n (point c x i) from d).apply_iterate _
  have b := u (q*n) (l.trans (Nat.le_mul_of_pos_right _ v))
  have m : point c x (q*n) ∈ U := by rw [point,iterate_mul]; exact a n
  have f : point c (point c x (q*n)) q = point c x q := by
    rw [point,point,← iterate_add_apply,add_comm,iterate_add_apply]
    exact ((u q l).const_mul q).eq
  rw [← fiber h m (show x ∈ U from a 0) f]
  exact b.apply.eq

@[expose] public def Seen (c p : ℂ) (b : ℝ) (n : ℕ) (x : ℂ) (j : ℕ) :=
  (∀ k < j, dist (point c x (n*k)) p < 2*b) ∧ b < dist (point c x (n*j)) p

public lemma Seen.eventual (a : Seen c p b n x j) :
    ∀ᶠ y in 𝓝 x, Seen c p b n y j := by
  have k (m : ℕ) := ((cont_point c (n*m)).dist (continuous_const (y:=p))).tendsto x
  have t : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range j, dist (point c y (n*i)) p < 2*b :=
    (eventually_all_finset _).mpr fun i m ↦ (k i).eventually_lt_const (a.1 i
      (Finset.mem_range.mp m))
  filter_upwards [t,(k j).eventually_const_lt a.2] with y f v using
    ⟨fun i m ↦ f i (Finset.mem_range.mpr m),v⟩

public lemma later_step (c x : ℂ) (n k : ℕ) :
    point c x (n*(k+1)) = point c (point c x (n*k)) n := by
  rw [Nat.mul_succ,add_comm,point,iterate_add_apply]
  rfl

namespace Windows

variable (W : Windows c c' z p i n G H R a b)
include W

public lemma trapped (d : ∀ j, dist (point c' x (n*j)) p ≤ b) :
    point c' x n = x := by
  let F (j : ℕ) := point c' x (n*j)
  have t (j) : F j ∈ ball p (2*b) := mem_ball.mpr (by
    have k : dist (F j) p ≤ b := d j
    linarith [W.inner_pos])
  have u (j) : F (j+1) = point c' (F j) n := later_step _ _ _ _
  have h (j : ℕ) : 4^j * dist (F 1) (F 0) ≤ dist (F (j+1)) (F j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 4)).trans
        ((W.expands _ (t (j+1)) _ (t j)).trans (by rw [← u,← u]))
  have L : F 1 = F 0 := by
    by_contra l
    obtain ⟨j,r⟩ := pow_unbounded_of_one_lt (2*b/dist (F 1) (F 0)) (by norm_num : (1:ℝ) < 4)
    apply ((div_lt_iff₀ (dist_pos.mpr l)).mp r).not_ge
    apply (h j).trans
    apply (dist_triangle _ p _).trans
    rw [dist_comm p]
    exact (add_le_add (d (j+1)) (d j)).trans (by linarith)
  simpa [F,point] using L

public lemma seen (h : Level c' q U V) (l : i ≤ q) (v : 0 < n)
    (t : x ∈ filled ((quad c')^[q]) U) (s : dist x z < 2*a) :
    ∃ j, Seen c' p b n (point c' x i) j := by
  classical
  let y := point c' x i
  have k : ∃ j, b < dist (point c' y (n*j)) p := by
    by_contra! g
    exact (W.enter x (mem_closedBall.mpr s.le)).2
      (periodic_fiber h t l v (W.trapped g))
  refine ⟨Nat.find k,fun j r ↦ ?_,Nat.find_spec k⟩
  exact (le_of_not_gt (Nat.find_min k r)).trans_lt (by linarith [W.inner_pos])

end Windows

end
end MandelbrotArea.Periods.Renorm.Julia
