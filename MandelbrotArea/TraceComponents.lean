module

public import MandelbrotArea.TracePoles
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Restricting the parameter trace to periods that divide its index
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open CenterCount

@[expose] public def roots (n : ℕ) : Finset ↑centers :=
  (params n 0).preimage Subtype.val (Subtype.val_injective.injOn)

public lemma root_iff {a : ↑centers} : a ∈ roots n ↔ duration a ∣ n+1 := by
  rw [roots,Finset.mem_preimage,mem (Nat.zero_le _),at_zero,← zero_start,duration,
    ← isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

public lemma root_eq {a : ↑centers} (t : a ∈ roots n) :
    duration a * ((n+1)/duration a) = n+1 := Nat.mul_div_cancel' (root_iff.mp t)

public lemma root_positive {a : ↑centers} (t : a ∈ roots n) : 0 < (n+1)/duration a := by
  by_contra! l
  have w := root_eq t
  rw [Nat.eq_zero_of_le_zero l,mul_zero] at w
  omega

public lemma image_roots (n : ℕ) : (roots n).image Subtype.val = params n 0 := by
  ext a
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,t,rfl⟩
    rwa [roots,Finset.mem_preimage] at t
  intro t
  have y := t
  rw [mem (Nat.zero_le _),at_zero] at y
  exact ⟨⟨a,n,y⟩,by rwa [roots,Finset.mem_preimage],rfl⟩

public lemma root_candidate {a : ↑centers} (t : a ∈ roots n) : a.val ∈ candidates (n+1) := by
  rw [roots,Finset.mem_preimage,mem (Nat.zero_le _),at_zero] at t
  exact candidate_iff.mpr ⟨n,n.lt_succ_self,t⟩

public lemma tests_supported (b : ∀ z ∈ candidates (n+1), AnalyticAt ℂ f z) :
    (∑ z ∈ candidates (n+1), tested n z f) = ∑ a ∈ roots n, tested n a.val f := by
  have v : Injective (Subtype.val : ↑centers → ℂ) := Subtype.val_injective
  rw [← Finset.sum_image (f:=fun z ↦ tested n z f) v.injOn,image_roots]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro z m
    rw [mem (Nat.zero_le _),at_zero] at m
    exact candidate_iff.mpr ⟨n,n.lt_succ_self,m⟩
  intro z s t
  obtain ⟨j,_,x⟩ := candidate_iff.mp s
  let a : ↑centers := ⟨z,j,x⟩
  let u := inverseBranch a
  have q : ¬index a+1 ∣ n+1 := by
    rw [← cycle,← root_iff,roots,Finset.mem_preimage]
    exact t
  exact regular_test (b _ s) (u.analytic _ (mem_ball_self u.pos))
    (right_ne_zero_of_mul_eq_one u.derivative) u.center
    (nonmultiple u (index_spec a).2 q)

public lemma tested_multiple (b : Branch a m 1) (s : ∀ j < m, critical j a ≠ 0)
    (p : AnalyticAt ℂ f a) (e : (m+1)*(k+1) = n+1) :
    tested n a f = (m+1:ℂ) * coeff (fun z ↦ f (b.g z) * deriv b.g z) k := by
  have t := principal b s k
  rw [e] at t
  have d : k ≤ n := by rw [Nat.succ_mul] at e; omega
  exact singular_test p (b.analytic _ (mem_ball_self b.pos))
    (right_ne_zero_of_mul_eq_one b.derivative) b.center _ d t

public lemma tested_root (a : ↑centers) (t : a ∈ roots n) (p : AnalyticAt ℂ f a.val) :
    tested n a.val f = (duration a:ℂ) * coeff
      (fun z ↦ f ((inverseBranch a).g z) * deriv (inverseBranch a).g z)
      ((n+1)/duration a - 1) := by
  have e := root_eq t
  rw [cycle] at e ⊢
  push_cast
  apply tested_multiple (inverseBranch a) (index_spec a).2 p
  have l := root_positive t
  rw [cycle] at l
  rwa [Nat.sub_add_cancel l]

end
end MandelbrotArea.Periods.Susceptibility
