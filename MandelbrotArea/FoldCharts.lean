module

public import MandelbrotArea.DiskPairs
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Charts with at most one critical passage

The folded case records a later, univalent chart containing the
critical value. This permits an induction without a global bound
on the number of critical values in a target disk.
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

@[expose] public def Later (c y : ℂ) (n : ℕ) (r : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ j > 0, ∃ k ≤ n, ∃ f, Pullback c y k r f ∧ c ∈ f '' disk ∧
    MapsTo ((quad c)^[j]) (g '' disk) (f '' disk)

public structure Cover (c y : ℂ) (n : ℕ) (r : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < r
  ana : AnalyticOnNhd ℂ g disk
  inj : InjOn g disk
  form : Pullback c y n r g ∨ (Later c y n r g ∧ ∃ a ∈ disk, ∀ z ∈ disk,
    (quad c)^[n] (g z) = y + (r:ℂ)*mobius a (z^2))

public lemma plain (h : Pullback c y n r g) : Cover c y n r g :=
  ⟨h.pos,h.ana,h.inj,.inl h⟩

public lemma Later.back (h : Later c y n r g) (t : ∀ z ∈ disk, quad c (f z) = g z) :
    Later c y (n+1) r f := by
  obtain ⟨j,p,k,l,G,a,v,b⟩ := h
  refine ⟨j+1,by omega,k,by omega,G,a,v,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [iterate_succ_apply,t z hz]
  exact b ⟨_,hz,rfl⟩

public lemma Cover.back (h : Cover c y n r g) (a : AnalyticOnNhd ℂ f disk)
    (t : ∀ z ∈ disk, quad c (f z) = g z) : Cover c y (n+1) r f := by
  refine ⟨h.pos,a,fun x m y u e ↦ h.inj m u (by rw [← t _ m,← t _ u,e]),?_⟩
  rcases h.form with b|⟨b,w,l,k⟩
  · exact .inl ⟨h.pos,a,fun z d ↦ by rw [iterate_succ_apply,t _ d,b.solves _ d]⟩
  exact .inr ⟨b.back t,w,l,fun z d ↦ by rw [iterate_succ_apply,t _ d,k _ d]⟩

public theorem Cover.regular (h : Cover c y n r g) (e : c ∉ g '' disk)
    (m : quad c x ∈ g '' disk) : ∃ f, Cover c y (n+1) r f ∧ x ∈ f '' disk := by
  obtain ⟨u,p,k⟩ := m
  have a : AnalyticOnNhd ℂ (fun z ↦ g z - c) disk := fun z d ↦ (h.ana _ d).sub analyticAt_const
  have b : ∀ w ∈ disk, g w-c ≠ 0 := fun w d t ↦ e ⟨_,d,sub_eq_zero.mp t⟩
  obtain ⟨v,j,_,s⟩ := a.exists_root b (n:=2) (by decide)
  have t (w) (d : w ∈ disk) : quad c (v w) = g w := by
    rw [quad,← s _ d,sub_add_cancel]
  have eq : (v u)^2 = x^2 := add_right_cancel ((t _ p).trans k)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with rfl|q
  · exact ⟨v,h.back j t,_,p,rfl⟩
  exact ⟨fun z ↦ -v z,h.back (fun z hz ↦ (j z hz).neg)
      (fun z hz ↦ by rw [quad,neg_sq]; exact t z hz),_,p,by simp [q]⟩

public theorem folded (h : Pullback c y n r g) (e : c ∈ g '' disk)
    (m : quad c x ∈ g '' disk) : ∃ f, Cover c y (n+1) r f ∧ x ∈ f '' disk := by
  obtain ⟨u,p,k⟩ := e
  let L := fun z ↦ g (mobius u z) - c
  obtain ⟨a,b⟩ := turn h.ana h.inj p
  have o : AnalyticOnNhd ℂ L disk := fun z d ↦ (a _ d).sub analyticAt_const
  have i : InjOn L disk := fun _ d _ w t ↦ b d w (sub_left_inj.mp t)
  obtain ⟨f,j,_,w⟩ := square_chart o i (by simp [L,k])
  have v : x ∈ squarePre (L '' disk) := by
    obtain ⟨z,d,t⟩ := m
    refine ⟨mobius u z,mapsTo_mobius (mem_ball_zero_iff.mp p) d,?_⟩
    simp [L,t,quad,mobius_mobius (mem_ball_zero_iff.mp p) (mem_ball_zero_iff.mp d)]
  have z (t) (m : t ∈ disk) : quad c (f t) = g (mobius u (t^2)) := by
    rw [quad,w _ m,show L (t^2) = _ from rfl,sub_add_cancel]
  have l : Later c y (n+1) r f := by
    refine ⟨1,one_pos,n,by omega,g,h,⟨u,p,k⟩,?_⟩
    rintro _ ⟨t,m,rfl⟩
    exact ⟨_,mapsTo_mobius (mem_ball_zero_iff.mp p) (disk_square m),(z _ m).symm⟩
  refine ⟨f,⟨h.pos,j.analytic,j.bij.injOn,.inr ⟨l,u,p,?_⟩⟩,j.bij.surjOn v⟩
  intro t m
  rw [iterate_succ_apply,z t m]
  exact h.solves _ (mapsTo_mobius (mem_ball_zero_iff.mp p) (disk_square m))

public lemma initial (p : 0 < r) (m : x ∈ ball y r) : ∃ g, Cover c y 0 r g ∧ x ∈ g '' disk := by
  let g := fun z : ℂ ↦ y+(r:ℂ)*z
  have t : Pullback c y 0 r g := ⟨p,fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id),fun _ _ ↦ rfl⟩
  exact ⟨g,plain t,(x-y)/(r:ℂ),mem_ball_zero_iff.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p,← dist_eq_norm]
    exact mem_ball.mp m),by unfold g; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),
      add_sub_cancel]⟩

end
end MandelbrotArea.Periods.Renorm.Recurrence
