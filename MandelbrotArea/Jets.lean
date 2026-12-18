module

public import MandelbrotArea.CenterSeries
public import MandelbrotArea.Taylor
import Mathlib.Tactic.Ring

/-!
# The finite arithmetic of inverse multiplier series

The input pair at each order consists of a parameter coefficient and
a marked-point coefficient. The orbit output consists of position and
dynamical derivative. All operations at a given order use finite sums.
-/

open Filter Finset
open scoped Topology

namespace MandelbrotArea.Periods.Jet
@[expose] public noncomputable section

abbrev Row := ℕ → ℂ × ℂ

def conv (f g : ℕ → ℂ) (k : ℕ) := ∑ i ∈ range (k+1), f i * g (k-i)

def step (x : Row) : ℕ → Row
  | 0 => fun k ↦ ((x k).2,if k = 0 then 1 else 0)
  | j+1 => fun k ↦
    let z := fun i ↦ (step x j i).1
    let m := fun i ↦ (step x j i).2
    (conv z z k + (x k).1, 2*conv z m k)

def input (g p : ℂ → ℂ) : Row := fun k ↦ (coeff g k,coeff p k)

lemma coeff_doubled {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (k : ℕ) :
    coeff (fun t ↦ 2*f t) k = 2*coeff f k := by
  simp only [two_mul]
  exact coeff_add h h k

lemma coeff_of_one (k : ℕ) : coeff (fun _ ↦ (1:ℂ)) k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [coeff]
  | succ k => simp [coeff,iteratedDeriv_const]

lemma coeff_of_id (k : ℕ) : coeff (fun t ↦ t) k = if k = 1 then 1 else 0 := by
  have h := coeff_shift (f := fun _ ↦ (1:ℂ)) analyticAt_const 1 k
  simp only [pow_one,mul_one,coeff_of_one] at h
  rw [h]
  split_ifs <;> first | rfl | omega

lemma step_correct {g p : ℂ → ℂ} (ga : AnalyticAt ℂ g 0) (pa : AnalyticAt ℂ p 0)
    (j k : ℕ) : step (input g p) j k =
      (coeff (fun t ↦ (orbit (g t) (p t) j).1) k,
       coeff (fun t ↦ (orbit (g t) (p t) j).2) k) := by
  have ana (i : ℕ) : AnalyticAt ℂ (fun t ↦ (orbit (g t) (p t) i).1) 0 ∧
      AnalyticAt ℂ (fun t ↦ (orbit (g t) (p t) i).2) 0 := by
    induction i with
    | zero => exact ⟨pa,analyticAt_const⟩
    | succ i h => exact ⟨(h.1.pow 2).add ga,(analyticAt_const.mul h.1).mul h.2⟩
  induction j generalizing k with
  | zero => simp [step,input,orbit,coeff_of_one]
  | succ j ih =>
    obtain ⟨u,v⟩ := ana j
    simp only [step,conv,ih,orbit,quad,sq,mul_assoc]
    rw [coeff_add (f := fun t ↦ (orbit (g t) (p t) j).1 * (orbit (g t) (p t) j).1)
        (u.mul u) ga,coeff_mul u u,
      coeff_doubled (f := fun t ↦ (orbit (g t) (p t) j).1 * (orbit (g t) (p t) j).2)
        (u.mul v),coeff_mul u v]
    rfl

lemma step_equation {a : ℂ} {n : ℕ} (b : Branch a n 1) (k : ℕ) :
    step (input b.g b.p) (n+1) k =
      ((input b.g b.p k).2,if k = 1 then 1 else 0) := by
  have op := Metric.mem_ball_self (x := (0:ℂ)) one_pos
  rw [step_correct (b.analytic 0 op) (b.cycle 0 op)]
  have h : ∀ᶠ t in 𝓝 0, (orbit (b.g t) (b.p t) (n+1)).1 = b.p t ∧
      (orbit (b.g t) (b.p t) (n+1)).2 = t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with t ht
    have e := b.equation t ht
    rwa [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  rw [coeff_congr (f := fun t ↦ (orbit (b.g t) (b.p t) (n+1)).1) (g := b.p)
    (h.mono fun _ h ↦ h.1) k,coeff_congr (f := fun t ↦ (orbit (b.g t) (b.p t) (n+1)).2)
      (g := fun t ↦ t) (h.mono fun _ h ↦ h.2) k,coeff_of_id]
  rfl

lemma step_zero (x : Row) (j : ℕ) : step x j 0 = orbit (x 0).1 (x 0).2 j := by
  induction j with
  | zero => simp [step,orbit]
  | succ j ih => simp [step,conv,orbit,ih,quad,sq,mul_assoc]

lemma step_prefix {x y : Row} {k : ℕ} (agree : ∀ i < k, x i = y i)
    (j : ℕ) : ∀ i < k, step x j i = step y j i := by
  induction j with
  | zero => intro i hi; simp [step,agree i hi]
  | succ j ih =>
    intro i hi
    simp only [step,conv,agree i hi]
    congr 2
    all_goals
      apply sum_congr rfl
      intro u hu
      rw [mem_range] at hu
      rw [ih u (by omega),ih (i-u) (by omega)]

lemma split_conv (f g : ℕ → ℂ) (k : ℕ) :
    conv f g (k+1) = f 0*g (k+1) + f (k+1)*g 0 +
      ∑ i ∈ range k, f (i+1)*g (k-i) := by
  rw [conv,sum_range_succ,sum_range_succ']
  simp only [Nat.sub_self,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  ring

lemma step_delta {x y : Row} {a : ℂ} {k : ℕ} (base : x 0 = (a,0))
    (agree : ∀ i < k+1, x i = y i) (empty : y (k+1) = 0) (n : ℕ) :
    (step x (n+1) (k+1)).1 = (step y (n+1) (k+1)).1 +
      deriv (critical n) a * (x (k+1)).1 ∧
    (step x (n+1) (k+1)).2 = (step y (n+1) (k+1)).2 +
      2 * dyn a n * (x (k+1)).2 := by
  have u (j : ℕ) :
      (∑ i ∈ range k, (step x j (i+1)).1 * (step x j (k-i)).1) =
        ∑ i ∈ range k, (step y j (i+1)).1 * (step y j (k-i)).1 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [step_prefix agree j _ (by omega : i+1 < k+1),step_prefix agree j _ (by omega : k-i < k+1)]
  have v (j : ℕ) :
      (∑ i ∈ range k, (step x j (i+1)).1 * (step x j (k-i)).2) =
        ∑ i ∈ range k, (step y j (i+1)).1 * (step y j (k-i)).2 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [step_prefix agree j _ (by omega : i+1 < k+1),step_prefix agree j _ (by omega : k-i < k+1)]
  have b : y 0 = (a,0) := (agree 0 (by omega)).symm.trans base
  induction n with
  | zero =>
    specialize u 0
    specialize v 0
    simp only [step] at u v
    simp only [step,split_conv,u,v,base,b,empty,dyn,orbit,critical]
    simp
    ring
  | succ n ih =>
    generalize e : n+1 = j
    simp only [step,split_conv,u,v,step_zero,base,b]
    subst j
    simp only [(orbit_from_zero a n).1,
      (orbit_from_zero a n).2,empty,Prod.fst_zero,ih.1,ih.2,param_succ,dyn_succ]
    constructor <;> ring

end
end MandelbrotArea.Periods.Jet
