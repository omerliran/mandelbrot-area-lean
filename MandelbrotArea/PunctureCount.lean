module

public import MandelbrotArea.DiskControl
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing distances from an omitted point by a finite cover

All constants come from one finite cover of the closed unit disk.
The number of annuli crossed cannot exceed the number of pieces
when each piece has a bounded ratio of distances from the omitted point.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public theorem count_ratio {F : ℂ → ℝ} (o : Continuous F) {ι : Type} [Fintype ι] (A : ι → Set ℂ)
    (h : IsPreconnected S) (p : ∀ w ∈ S, ∃ i, w ∈ A i)
    (k : ∀ i, ∀ v ∈ A i, ∀ w ∈ A i, F v ≤ 9*F w)
    (r : 0 < F y) (m : x ∈ S) (t : y ∈ S) :
    F x ≤ 10^Fintype.card ι * F y := by
  classical
  let N := Fintype.card ι
  by_contra! l
  have d (i : Fin (N+1)) : ∃ v ∈ S, F v = 10^i.val * F y := by
    apply h.intermediate_value t m o.continuousOn
    exact ⟨le_mul_of_one_le_left r.le (one_le_pow₀ (by norm_num)),
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
        (Nat.le_of_lt_succ i.isLt)) r.le).trans l.le⟩
  choose w z v using d
  choose j a using fun i ↦ p _ (z i)
  have u (i q : Fin (N+1)) (f : i < q) (g : j i = j q) : False := by
    have y := a i
    rw [g] at y
    have b₀ := k (j q) _ (a q) _ y
    rw [v,v] at b₀
    have l := lt_of_lt_of_le (show (9:ℝ)*10^i.val < 10^(i.val+1) by
      rw [pow_succ,mul_comm]; exact mul_lt_mul_of_pos_left (by norm_num) (by positivity))
      (pow_le_pow_right₀ (by norm_num) (show i.val+1 ≤ q.val from f))
    rw [← mul_assoc] at b₀
    exact (mul_lt_mul_of_pos_right l r).not_ge b₀
  obtain ⟨i,q,d,a⟩ := Fintype.exists_ne_map_eq_of_card_lt j
    (by rw [Fintype.card_fin]; exact N.lt_succ_self)
  exact (lt_or_gt_of_ne d).elim (fun l ↦ u i q l a) fun l ↦ u q i l a.symm

public theorem count {ι : Type} [Fintype ι] (A : ι → Set ℂ)
    (h : IsPreconnected S) (p : ∀ w ∈ S, ∃ i, w ∈ A i)
    (k : ∀ i, ∀ v ∈ A i, ∀ w ∈ A i, dist v b ≤ 9*dist w b)
    (e : b ∉ S) (m : x ∈ S) (t : y ∈ S) :
    dist x b ≤ 10^Fintype.card ι * dist y b :=
  count_ratio (continuous_id.dist continuous_const) A h p k
    (dist_pos.mpr (show y ≠ b from fun u ↦ e (u ▸ t))) m t

@[expose] public def Net (T : Finset ↥(closedBall (0:ℂ) 1)) :=
  ∀ z ∈ disk, ∃ i : ↥T, dist z i.val.val < 1/8192

public theorem net : ∃ T, Net T := by
  let f (u : ↥(closedBall (0:ℂ) 1)) := ball u.val (1/8192)
  obtain ⟨T,v⟩ := (isCompact_closedBall 0 1).elim_finite_subcover f (fun _ ↦ isOpen_ball)
    (fun z m ↦ mem_iUnion.mpr ⟨⟨z,m⟩,mem_ball_self (by norm_num)⟩)
  refine ⟨T,fun z a ↦ ?_⟩
  obtain ⟨i,j⟩ := mem_iUnion.mp (v (ball_subset_closedBall a))
  obtain ⟨t,k⟩ := mem_iUnion.mp j
  exact ⟨⟨i,t⟩,k⟩

@[expose] public def Guard (U : Set ℂ) (y : ℂ) (r : ℝ) :=
  0 < r ∧ ball y (2*r) ⊆ U

@[expose] public def UniformAt (c : ℂ) (U : Set ℂ) (n : ℕ) :=
  ∀ y r, Guard U y r → ∀ x, (quad c)^[n] x ∈ ball y r →
    ∃ g, Cover c y n r g ∧ x ∈ g '' disk

public lemma Guard.shrink (h : Guard U y r) (p : ‖a‖ ≤ 1) :
    Guard U (y+(r:ℂ)*a) (r/2) := by
  refine ⟨half_pos h.1,fun z m ↦ h.2 (mem_ball.mpr ?_)⟩
  apply (dist_triangle _ (y+(r:ℂ)*a) _).trans_lt
  rw [dist_eq_norm (y+(r:ℂ)*a) y,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg h.1.le]
  linarith [mem_ball.mp m,mul_le_of_le_one_right h.1.le p]

public lemma scale (h : 0 < r) (m : dist x a < 1/8192) :
    y+(r:ℂ)*x ∈ ball (y+(r:ℂ)*a) (r/2/4096) := by
  rw [mem_ball,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg h.le,← dist_eq_norm]
  linarith [mul_lt_mul_of_pos_left m h]

end
end MandelbrotArea.Periods.Renorm.Recurrence
