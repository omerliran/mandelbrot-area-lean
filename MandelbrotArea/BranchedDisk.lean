module

public import MandelbrotArea.ExpansionDomain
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
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Inverse images of a disk containing at most one postcritical point

The marked value, if present, is the center of the disk. Every point
in an inverse image belongs to a chart in which the forward iterate
is linear or quadratic. The quadratic case records an earlier visit
to zero, so the same branch cannot ramify again.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

@[expose] public def Isolated (c y : ℂ) (r : ℝ) :=
  ∀ i, critical i c ∈ ball y r → critical i c = y

public structure Sheet (c y : ℂ) (n : ℕ) (r : ℝ) (g : ℂ → ℂ) (d : ℕ) : Prop where
  pos : 0 < r
  degree : d = 1 ∨ d = 2
  ana : AnalyticOnNhd ℂ g disk
  inj : InjOn g disk
  solves : ∀ w ∈ disk, point c (g w) n = y+(r:ℂ)*w^d
  branch : d = 2 → ∃ i < n, point c (g 0) i = 0

namespace Sheet
variable (s : Sheet c y n r g d)
include s

public lemma target {w : ℂ} (b : w ∈ disk) : point c (g w) n ∈ ball y r := by
  have a := s.pos
  rw [s.solves _ b,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg a.le,norm_pow]
  exact mul_lt_of_lt_one_right a (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp b)
    (by rcases s.degree with rfl|rfl <;> decide))

public lemma ramifies (e : c ∉ centers) (o : Isolated c y r)
    (l : c ∈ g '' disk) : g 0 = c ∧ d = 1 := by
  obtain ⟨w,t,k⟩ := l
  have h : critical n c = y := o n (by
    have j := s.target t
    rwa [k,point,← critical_eq] at j)
  have p : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.pos.ne'
  have u : w = 0 := by
    have v := s.solves w t
    rw [k,point,← critical_eq,h] at v
    exact eq_zero_of_pow_eq_zero (or_iff_not_imp_left.mp (mul_eq_zero.mp
      (add_eq_left.mp v.symm)) p)
  rw [u] at k
  refine ⟨k,s.degree.resolve_right (fun b ↦ ?_)⟩
  obtain ⟨i,_,v⟩ := s.branch b
  rw [k,point,← critical_eq] at v
  exact e ⟨_,v⟩

public lemma regular (l : c ∉ g '' disk) (m : quad c x ∈ g '' disk) :
    ∃ f, Sheet c y (n+1) r f d ∧ x ∈ f '' disk := by
  obtain ⟨u,p,k⟩ := m
  have a : AnalyticOnNhd ℂ (fun z ↦ g z - c) disk := fun z h ↦ (s.ana _ h).sub analyticAt_const
  have b : ∀ w ∈ disk, g w-c ≠ 0 := fun w h t ↦ l ⟨_,h,sub_eq_zero.mp t⟩
  obtain ⟨v,h,_,j⟩ := a.exists_root b (n:=2) (by decide)
  have t (w) (e : w ∈ disk) : quad c (v w) = g w := by
    rw [quad,← j _ e,sub_add_cancel]
  have build {f : ℂ → ℂ} (w : AnalyticOnNhd ℂ f disk)
      (a : ∀ z ∈ disk, quad c (f z) = g z) : Sheet c y (n+1) r f d := by
    refine ⟨s.pos,s.degree,w,?_,?_,?_⟩
    · intro z hz y hy e
      exact s.inj hz hy (by rw [← a _ hz,← a _ hy,e])
    · intro z hz
      rw [point,iterate_succ_apply,a _ hz]
      exact s.solves _ hz
    · intro b
      obtain ⟨i,v,h⟩ := s.branch b
      exact ⟨i+1,by omega,by rw [point,iterate_succ_apply,a _ Charts.center_mem]; exact h⟩
  have eq : (v u)^2 = x^2 := add_right_cancel ((t _ p).trans k)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with rfl|q
  · exact ⟨v,build h t,_,p,rfl⟩
  · exact ⟨fun z ↦ -v z,build (fun z hz ↦ (h z hz).neg)
      (fun z hz ↦ by rw [quad,neg_sq]; exact t z hz),_,p,by simp [q]⟩

public lemma ramified (e : c ∉ centers) (o : Isolated c y r)
    (l : c ∈ g '' disk) (m : quad c x ∈ g '' disk) :
    ∃ f, Sheet c y (n+1) r f 2 ∧ x ∈ f '' disk := by
  obtain ⟨k,b⟩ := s.ramifies e o l
  let L := fun z ↦ g z - c
  have a : AnalyticOnNhd ℂ L disk := fun z h ↦ (s.ana _ h).sub analyticAt_const
  have i : InjOn L disk := fun _ u _ v t ↦ s.inj u v (sub_left_inj.mp t)
  obtain ⟨f,j,h,w⟩ := square_chart a i (sub_eq_zero.mpr k)
  have u : x ∈ squarePre (L '' disk) := by
    obtain ⟨z,d,t⟩ := m
    exact ⟨_,d,by simp [L,t,quad]⟩
  refine ⟨f,⟨s.pos,Or.inr rfl,j.analytic,j.bij.injOn,?_,fun _ ↦
    ⟨0,Nat.succ_pos _,h⟩⟩,j.bij.surjOn u⟩
  intro z hz
  rw [point,iterate_succ_apply,quad,w _ hz,show L (z^2)=_ from rfl,sub_add_cancel]
  simpa only [b,pow_one,point] using s.solves _ (disk_square hz)

end Sheet

public theorem chart (a : 0 < r) (e : c ∉ centers) (o : Isolated c y r)
    (h : point c x n ∈ ball y r) :
    ∃ g d, Sheet c y n r g d ∧ x ∈ g '' disk := by
  induction n generalizing x with
  | zero =>
    have u : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne'
    refine ⟨fun z ↦ y+(r:ℂ)*z,1,⟨a,Or.inl rfl,fun _ _ ↦
      analyticAt_const.add (analyticAt_const.mul analyticAt_id),fun _ _ _ _ t ↦
      mul_left_cancel₀ u (add_left_cancel t),fun _ _ ↦ by simp [point],by simp⟩,
      (x-y)/(r:ℂ),?_,by dsimp only; rw [mul_div_cancel₀ _ u,add_sub_cancel]⟩
    rw [disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg a.le,div_lt_one a,
      ← dist_eq_norm]
    exact mem_ball.mp h
  | succ n ih =>
    rw [point,iterate_succ_apply] at h
    obtain ⟨g,d,s,m⟩ := ih (x:=quad c x) h
    by_cases t : c ∈ g '' disk
    · obtain ⟨f,k,u⟩ := s.ramified e o t m
      exact ⟨_,2,k,u⟩
    · obtain ⟨f,k,u⟩ := s.regular t m
      exact ⟨_,d,k,u⟩

end
end MandelbrotArea.Periods.Renorm.Expansion
