module

public import MandelbrotArea.DistortionMean
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing two geometric means across the critical return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}

open Susceptibility

open MeasureTheory MeromorphicOn Real


public theorem spatial_factor (v : FirstHit a n) (l : m ≤ n) (x : ℂ) :
    mulAt a (quad a x) m = (2:ℂ)^m * ∏ z ∈ forest a m, (x-z) := by
  induction m with
  | zero => simp [mulAt,orbit,forest]
  | succ m ih =>
    have t : point a (quad a x) m = (quad a)^[m+1] x := rfl
    rw [mulAt_step,t,ih (by omega),forest_step,Finset.prod_union (next_disjoint v l),
      tree_product v l,pow_succ]
    ring

/-- Spatial derivative mean in the dynamical plane on the circle
a + r² exp(2it), traversed twice. -/
public theorem spatial_mean (v : FirstHit a n) (l : m ≤ n) (p : 0 < r) :
    mean 0 r (fun z ↦ mulAt a (quad a z) m) = spatial a m r := by
  simp_rw [spatial_factor v l]
  rw [mean_factors p _ (pow_ne_zero m two_ne_zero : (2:ℂ)^m ≠ 0),norm_pow,Complex.norm_ofNat]
  simp [spatial]


/-- Match exactly the affordable preimages. Products over all the
remaining preimages are automatically capped at one. -/
public theorem mean_weighted (H : ↑components) (p : 0 < R)
    (w : m < period H) (u : clear (central H).val R m) :
    R*Periods.jac H*‖dyn (central H) m‖ ≤
      mean (central H).val R (fun x ↦ dyn x (period H+m)) *
      ∏ z ∈ forest (central H).val m,
        min 1 (preCost (central H) (period H-1) z / (R*Periods.jac H)) := by
  classical
  let a := (central H).val
  let J := Periods.jac H
  let P := preCost a (period H-1)
  let T := (forest a m).filter fun z ↦ P z < R*J
  choose i l y r using fun z : ↥T ↦ forest_iff.mp (Finset.mem_filter.mp z.property).1
  have k : Injective (fun z : ↥T ↦ (i z,z.val)) :=
    fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)
  obtain ⟨L,t,h⟩ := match_all p (central_hit H) u i Subtype.val k (fun z ↦ ⟨l z,y z⟩)
    r (fun z ↦ (Finset.mem_filter.mp z.property).2)
  have d : ∀ x ∈ Finset.univ.image L, x ∈ ball a R ∧ x ≠ a ∧
      ∃ j < period H+m, critical j x = 0 := by
    intro x b
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp b
    obtain ⟨c,s⟩ := nearby_iff.mp (h z).1
    have := y z
    exact ⟨c,(h z).2.1,_,by omega,s⟩
  have j := mean_orbit H p w _ d
  rw [Finset.prod_image t.injOn] at j
  have v := mul_pos p (jac_pos H)
  have o : (∏ z ∈ forest a m, min 1 (P z / (R*J))) =
      (∏ z : ↥T, P z / (R*J)) := by
    change _ = ∏ z ∈ T.attach, P z / (R*J)
    rw [Finset.prod_attach T (fun z ↦ P z / (R*J))]
    unfold T
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl ?_
    intro z _
    split_ifs with b
    · exact min_eq_right ((div_le_one v).mpr (le_of_lt b))
    exact min_eq_left ((one_le_div v).mpr (le_of_not_gt b))
  refine j.trans (mul_le_mul_of_nonneg_left ?_ mean_pos.le)
  rw [o]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
  intro z _
  rw [div_le_div_iff₀ p v,mul_comm _ J,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h z).2.2 p.le

/-- A lower comparison with no supremum on either circle. At an exact
critical return the growth on the parameter circle dominates the
spatial growth on a circle centered at the critical value. -/
public theorem mean_comparison (H : ↑components) (p : 0 < R)
    (w : m < period H) (u : clear (central H).val R m) :
    R*Periods.jac H * mean 0 (probe (central H) (period H-1) (R*Periods.jac H))
      (fun z ↦ mulAt (central H) (quad (central H) z) m) ≤
    mean (central H) R (fun x ↦ dyn x (period H+m)) := by
  have d := mul_pos p (jac_pos H)
  have l : m ≤ period H-1 := by omega
  have b := probe_pos (central_hit H) d
  have y := spatial_pos (central H).val m b
  rw [spatial_mean (central_hit H) l b]
  have s : 0 < ‖dyn (central H) m‖ :=
    norm_pos_iff.mpr (dyn_before_return (fun i z ↦ (central_hit H).earlier i (by omega)))
  apply le_of_mul_le_mul_right _ s
  have q := mul_le_mul_of_nonneg_right (mean_weighted H p w u) y.le
  rw [mul_assoc (mean _ _ _),mul_comm (∏ _ ∈ _, _),discount (central_hit H) l d] at q
  exact le_trans (le_of_eq (by ring)) q

public lemma spatial_mono (a : ℂ) (m : ℕ) (e : r ≤ s) :
    spatial a m r ≤ spatial a m s := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2^m)
  exact Finset.prod_le_prod₀ (fun _ _ ↦ le_max_of_le_right (norm_nonneg _))
    (fun _ _ ↦ max_le_max e le_rfl)

public theorem mean_bound (H : ↑components) (p : 0 < R)
    (w : m < period H) (u : clear (central H).val R m) (b : 0 < K)
    (s : mean (central H) R (fun x ↦ dyn x (period H+m)) ≤
      K * mean 0 (probe (central H) (period H-1) K)
        (fun z ↦ mulAt (central H) (quad (central H) z) m)) :
    R*Periods.jac H ≤ K := by
  have d := mul_pos p (jac_pos H)
  have l : m ≤ period H-1 := by omega
  have t := (mean_comparison H p w u).trans s
  have v := probe_pos (central_hit H) b
  rw [spatial_mean (central_hit H) l v,
    spatial_mean (central_hit H) l (probe_pos (central_hit H) d)] at t
  by_contra! e
  apply (mul_lt_mul_of_pos_right e (spatial_pos (central H).val m v)).not_ge
  refine le_trans (mul_le_mul_of_nonneg_left (spatial_mono _ _ ?_) d.le) t
  exact div_le_div_of_nonneg_right e.le (by positivity)

end
end MandelbrotArea.Periods.Distortion
