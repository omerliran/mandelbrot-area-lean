module

public import MandelbrotArea.CenterProducts
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform lower bound for all the orbit equations at one parameter

At an attracting parameter with an infinite critical orbit, the
closure of the postcritical set stays a positive distance from
zero and contains no antipodal pair.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

open ReturnJet

@[expose] public def tail (c : ℂ) := closure (Set.range (fun j ↦ critical j c))

public lemma tail_compact (h : c ∈ M) : IsCompact (tail c) := by
  refine (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  rintro _ ⟨j,rfl⟩
  exact mem_closedBall_zero_iff.mpr (critical_bound h j)

public lemma cycles {p : ℂ} {q : ℕ} (h : Attracts c p q) (v : x ∈ tail c) :
    x ∈ Set.range (fun j ↦ critical j c) ∨ IsPeriodicPt (quad c) q x := by
  let S := (fun i ↦ (quad c)^[i] p) '' Iio q
  by_cases e : x ∈ S
  · obtain ⟨j,_,rfl⟩ := e
    exact Or.inr ((show IsPeriodicPt (quad c) q p from h.fix).apply_iterate j)
  have u : IsClosed S := ((finite_Iio q).image _).isClosed
  obtain ⟨r,y,l⟩ := nhds_basis_closedBall.mem_iff.mp (u.isOpen_compl.mem_nhds e)
  obtain ⟨j,b⟩ := eventually_atTop.mp (h.captured isClosed_closedBall.isOpen_compl
    (fun i hi m ↦ l m ⟨i,hi,rfl⟩))
  let T := (fun i ↦ critical i c) '' Iio j
  have w : tail c ⊆ T ∪ (ball x r)ᶜ := by
    refine closure_minimal ?_ ((((finite_Iio j).image _).isClosed).union isOpen_ball.isClosed_compl)
    rintro _ ⟨i,rfl⟩
    rcases lt_or_ge i j with a|a
    · exact Or.inl ⟨i,a,rfl⟩
    · right
      simp only [critical_eq]
      exact fun f ↦ b i a (ball_subset_closedBall f)
  obtain ⟨i,_,g⟩ := (w v).resolve_right (fun y₁ ↦ y₁ (mem_ball_self y))
  exact Or.inl ⟨i,g⟩

public lemma orbit_inj (e : ¬ finiteCritical c) : Injective (point c 0) := by
  suffices ∀ i j : ℕ, i < j → point c 0 i ≠ point c 0 j by
    intro i j d
    rcases lt_trichotomy i j with l|l|l
    · exact (this _ _ l d).elim
    · exact l
    · exact (this _ _ l d.symm).elim
  intro i j l d
  refine e (finite_of_repeat (i:=i) (j:=j-i) ?_ (Nat.sub_pos_of_lt l))
  change (quad c)^[j-i] ((quad c)^[i] 0) = _
  rw [← iterate_add_apply,Nat.sub_add_cancel l.le]
  exact d.symm

public lemma no_zero (h : c ∈ attracting) (e : c ∉ centers) (v : x ∈ tail c) : x ≠ 0 := by
  obtain ⟨q,u⟩ := mem_iUnion.mp h
  obtain ⟨p,b⟩ := mem_test.mp u
  rintro rfl
  rcases cycles b v with ⟨j,m⟩|m
  · exact e ⟨j,m⟩
  · exact e ⟨q-1,by rw [← zero_start,Nat.sub_add_cancel b.pos]; exact m⟩

private lemma closed_step {q : ℕ} {y : ℂ} (e : ¬finiteCritical c)
    (g : y ∈ Set.range (fun i ↦ critical i c) ∨ IsPeriodicPt (quad c) q y)
    (l : 0 < q) (d : quad c x = quad c y) (u : x ∈ Set.range (fun i ↦ critical i c)) :
    x = y := by
  obtain ⟨i,rfl⟩ := u
  simp only [← zero_start] at d ⊢
  rcases g with ⟨j,rfl⟩|w
  · simp only [← zero_start] at d ⊢
    have j₀ : i+1+1 = j+1+1 := orbit_inj e (by
      unfold point
      rw [iterate_succ_apply',iterate_succ_apply' _ (j+1)]
      exact d)
    rw [show i=j by omega]
  · refine (e (finite_of_repeat (i:=i+1+1) ?_ l)).elim
    unfold point
    rw [iterate_succ_apply',d]
    exact w.apply

public lemma injective_on_tail (h : c ∈ attracting) (e : c ∉ centers) :
    InjOn (quad c) (tail c) := by
  obtain ⟨q,u⟩ := mem_iUnion.mp h
  obtain ⟨p,b⟩ := mem_test.mp u
  have a : ¬finiteCritical c := fun r ↦ e (r.center h)
  intro x hx y hy l
  rcases cycles b hx with t|t
  · exact closed_step a (cycles b hy) b.pos l t
  rcases cycles b hy with v|v
  · exact (closed_step a (Or.inr t) b.pos l.symm v).symm
  have r := congrArg ((quad c)^[q-1]) l
  rwa [← iterate_succ_apply,← iterate_succ_apply,show (q-1).succ = q from Nat.sub_add_cancel b.pos,t.eq,v.eq] at r

public theorem lower (h : c ∈ attracting) (e : c ∉ centers) :
    ∃ d : ℝ, 0 < d ∧ ∀ n k : ℕ, d ≤ ‖equation n k c‖ := by
  have u := tail_compact (all_subset h)
  have l (j : ℕ) : critical j c ∈ tail c := subset_closure ⟨j,rfl⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,m⟩ := (u.prod (u.insert 0)).exists_isMinOn
    ⟨(critical 0 c,0),l 0,mem_insert _ _⟩ (continuous_fst.add continuous_snd).norm.continuousOn
  refine ⟨‖x+y‖,norm_pos_iff.mpr ?_,fun n k ↦ m (show (critical n c,point c 0 k) ∈ tail c ×ˢ insert 0 (tail c) from ⟨l n,?_⟩)⟩
  · rcases hy with rfl|v
    · simpa using no_zero h e hx
    intro d
    have s := eq_neg_of_add_eq_zero_left d
    have yx := injective_on_tail h e hx v (by rw [quad,quad,s,neg_sq])
    exact no_zero h e hx (neg_eq_self.mp ((congrArg Neg.neg yx).trans s.symm))
  · cases k with
    | zero => exact mem_insert _ _
    | succ k => rw [point,zero_start]; exact mem_insert_of_mem _ (l k)

end
end MandelbrotArea.Periods.CenterCount
