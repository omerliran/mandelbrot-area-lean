module

public import MandelbrotArea.PackingDepth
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A packing theorem for univalent functions omitting earlier centers

Only the order of the centers matters. The images need not be
disjoint or nested.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


namespace Packing

variable {I J : Finset ℕ}

variable {F : ℕ → ℂ → ℂ} {P : ℕ → ℂ} {W : ℕ → ℝ}
variable {L : ℕ → Index} {A : Index}
variable {α B : ℝ}

public structure Ordered (I : Finset ℕ) (F : ℕ → ℂ → ℂ) (W : ℕ → ℝ) : Prop where
  sheet : ∀ i ∈ I, Sheet (F i)
  misses : ∀ i ∈ I, 0 ∉ F i '' ball 0 1
  earlier : ∀ i ∈ I, ∀ j ∈ I, j < i → F j 0 ∉ F i '' ball 0 1
  size : ∀ i ∈ I, ‖F i 0‖ ≤ 2
  pos : ∀ i ∈ I, 0 ≤ W i
  large : ∀ i ∈ I, ∃ t : ℝ, 1 ≤ t ∧ 40 ≤ ‖F i (clock t)‖ ∧ 2*W i*t^2 ≤ ‖F i (clock t)‖

namespace Ordered

variable (d : Ordered I F W)
include d

public lemma closest (i : ℕ) (m : i ∈ I) :
    ∃ p ∉ F i '' ball 0 1, dist (F i 0) p ≤ 2 ∧
      ∀ j ∈ I, j < i → dist (F i 0) p ≤ dist (F i 0) (F j 0) := by
  let J := insert 0 ((I.filter (· < i)).image fun j ↦ F j 0)
  have v : (0:ℂ) ∈ J := Finset.mem_insert_self _ _
  obtain ⟨p,h,e⟩ := J.exists_min_image (dist (F i 0)) ⟨0,v⟩
  refine ⟨p,?_,(e _ v).trans (by rw [dist_zero_right]; exact d.size i m),?_⟩
  · rcases Finset.mem_insert.mp h with rfl|k
    · exact d.misses i m
    obtain ⟨j,l,rfl⟩ := Finset.mem_image.mp k
    obtain ⟨a,b⟩ := Finset.mem_filter.mp l
    exact d.earlier i m _ a b
  intro j a b
  exact e _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨a,b⟩)))

public lemma patch : ∃ P, Patch I F P W ⟨-2,-2⟩ 4 := by
  classical
  choose! P m s a using d.closest
  refine ⟨P,by norm_num,d.sheet,m,d.earlier,a,?_,?_,d.pos,?_⟩
  · intro i u
    have v := d.size i u
    have r := abs_le.mp ((Complex.abs_re_le_norm _).trans v)
    have q := abs_le.mp ((Complex.abs_im_le_norm _).trans v)
    exact ⟨⟨r.1,by change _ ≤ -2+4; linarith⟩,⟨q.1,by change _ ≤ -2+4; linarith⟩⟩
  · exact fun i u ↦ (s i u).trans (by norm_num)
  intro i u
  obtain ⟨t,l,b,y⟩ := d.large i u
  have e := dist_triangle (F i (clock t)) (P i) (F i 0)
  have k := dist_triangle (F i (clock t)) (F i 0) 0
  rw [dist_zero_right,dist_zero_right] at k
  rw [dist_comm (P i)] at e
  refine ⟨t,l,?_,?_⟩
  · rw [flow,one_mul]
    linarith [d.size i u,s i u]
  rw [load,flow,one_mul,le_div_iff₀ (by nlinarith : 0 < t^2)]
  linarith [d.size i u,s i u]

end Ordered

public theorem packing :
    ∃ α C : ℝ, 1 < α ∧ α < 2 ∧ 0 < C ∧
      ∀ {I F W}, Ordered I F W → ∑ i ∈ I, (W i)^α ≤ C := by
  obtain ⟨a,p,B,b⟩ := exponent
  have := b.pos
  refine ⟨p,B*4^p,b.gt,b.lt,by positivity,?_⟩
  intro I F W d
  obtain ⟨P,h⟩ := d.patch
  exact b.packing h

end Packing

end
end MandelbrotArea.Univalent
