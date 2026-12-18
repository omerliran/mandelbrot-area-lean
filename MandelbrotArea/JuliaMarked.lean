module

public import MandelbrotArea.JuliaCycles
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
# Strictly preperiodic points in every nondegenerate continuum

Choose one eventually periodic point in each of the finitely
many target arcs. Before taking the next branch avoid all first
preimages of their finite orbits. This forces the tail of the
point obtained in the source to have length at least two.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma RegularPoint.finite (a : RegularPoint c x) : (range (point c x)).Finite := by
  obtain ⟨p,_,n,v,m,i,d⟩ := a
  have u : IsPeriodicPt (quad c) n (point c x i) := d.symm ▸
    (show IsPeriodicPt (quad c) n p from m)
  apply ((finite_Iio (n+i)).image (point c x)).subset
  rintro _ ⟨j,rfl⟩
  by_cases t : j < i
  · exact ⟨j,show j < n+i by omega,rfl⟩
  refine ⟨(j-i)%n+i,show (j-i)%n+i < n+i from Nat.add_lt_add_right (Nat.mod_lt _ v) _,?_⟩
  unfold point at u ⊢
  rw [iterate_add_apply,u.iterate_mod_apply,← iterate_add_apply,Nat.sub_add_cancel (not_lt.mp t)]

public lemma RegularPoint.back (m : RegularPoint c (point c x i)) : RegularPoint c x := by
  obtain ⟨p,v,n,u,g,j,d⟩ := m
  exact ⟨p,v,n,u,g,j+i,by rw [point,iterate_add_apply]; exact d⟩

public lemma RegularPoint.safe (m : RegularPoint c x) (j : ℕ) : point c x j ≠ 0 := by
  obtain ⟨p,v,n,u,g,i,d⟩ := m
  have q : IsPeriodicPt (quad c) n p := g
  intro t
  have r : point c x ((n*(j+1))+i) = p := by
    rw [point,iterate_add_apply]
    change point c (point c x i) _ = p
    rw [d]
    exact (q.mul_const (j+1)).eq
  have b := Nat.le_mul_of_pos_left (j+1) u
  obtain ⟨k,f⟩ := Nat.exists_eq_add_of_le
    (show j+1 ≤ n*(j+1)+i by omega)
  rw [f,show j+1+k = k+1+j by omega,point,iterate_add_apply] at r
  unfold point at t
  rw [t,zero_start] at r
  exact v ⟨k,r⟩

@[expose] public def Marked (c x : ℂ) :=
  RegularPoint c x ∧ ∀ n : ℕ, 0 < n → point c (quad c x) n ≠ quad c x

public lemma later (a : IsPeriodicPt (quad c) n (quad c x))
    (p : 0 < n) (i : ℕ) : quad c x ∈ range (point c (point c x i)) := by
  have b := Nat.le_mul_of_pos_left i p
  obtain ⟨k,l⟩ := Nat.exists_eq_add_of_le (show i ≤ n*i+1 by omega)
  refine ⟨k,?_⟩
  rw [point,point,← iterate_add_apply,add_comm,← l,iterate_succ_apply]
  exact (a.mul_const i).eq

public theorem marks (k : Piece c K) (u : K.Nontrivial)
    (h : Recurrence.Nonrecurrent c) :
    ∃ x ∈ K, Marked c x := by
  obtain ⟨T₀,m,v₀⟩ := finite_targets h
  choose z a v using regular_targets h m v₀
  let T := ⋃ i, range (point c (z i))
  have b : T.Finite := finite_iUnion fun i ↦ (v i).finite
  obtain ⟨V,l,d,r,s⟩ := k.except_one u h 0
  let F := V ∩ quad c ⁻¹' T
  have m : F.Finite := (b.subset (show quad c '' F ⊆ T from
    image_subset_iff.mpr inter_subset_right)).of_finite_image
      ((l.univalent h s).mono inter_subset_left)
  obtain ⟨W,g,t,q,f⟩ := l.except d h m
  obtain ⟨y,Y,j,_,A⟩ := g.branch t h
  obtain ⟨D,r₀,k⟩ := v₀ y Y
  let i : ↥T₀ := ⟨D,r₀⟩
  obtain ⟨x,w,o⟩ := A.hit (k (a i))
  refine ⟨x,r (q w),RegularPoint.back (i:=j) (by rw [o]; exact v i),fun n p L ↦ ?_⟩
  have H := later (show IsPeriodicPt (quad c) n (quad c x) from L) p j
  rw [o] at H
  exact disjoint_left.mp f w ⟨q w,mem_iUnion.mpr ⟨i,H⟩⟩

end
end MandelbrotArea.Periods.Renorm.Julia
