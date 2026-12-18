module

public import MandelbrotArea.CarvedChart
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
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lifting after a cut
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

public lemma Chart.source_open (p : Chart c R i φ g) : IsOpen (g '' disk) :=
  (DiskMap.of_bij p.source.ana ⟨mapsTo_image _ _,p.source.inj,surjOn_image _ _⟩).openImage
    _ isOpen_ball Subset.rfl

public lemma Chart.lift (p : Chart c R n φ g) (e : c ∉ g '' disk)
    (k : IsPreconnected S) (m : MapsTo (quad c) S (g '' disk)) :
    ∃ f, Chart c R (n+1) φ f ∧ S ⊆ f '' disk := by
  have h : AnalyticOnNhd ℂ (fun z ↦ g z-c) disk :=
    fun z u ↦ (p.source.ana _ u).sub analyticAt_const
  have a (w) (d : w ∈ disk) : g w-c ≠ 0 := fun b ↦ e ⟨w,d,sub_eq_zero.mp b⟩
  obtain ⟨f,l,_,v⟩ := h.exists_root a (n:=2) (by decide)
  have s (w) (d : w ∈ disk) : quad c (f w) = g w := by rw [quad,← v _ d,sub_add_cancel]
  have t (w) (d : w ∈ disk) : quad c (-f w) = g w := by rw [quad,neg_sq]; exact s w d
  have make (w : ℂ → ℂ) (i : AnalyticOnNhd ℂ w disk)
      (j : ∀ z ∈ disk, quad c (w z) = g z) : Chart c R (n+1) φ w := by
    refine ⟨p.target,p.base,p.bound,⟨i,?_⟩,
      fun z b ↦ by rw [iterate_succ_apply,j _ b,p.solves _ b]⟩
    exact fun x m y b e ↦ p.source.inj m b (by rw [← j _ m,← j _ b,e])
  have u := make f l s
  have d := make (fun w ↦ -f w) (fun w b ↦ (l _ b).neg) t
  have D : Disjoint (f '' disk) ((fun w ↦ -f w) '' disk) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,j,rfl⟩ ⟨z,b,o⟩
    change -f z = f x at o
    have E := p.source.inj b j (by rw [← t _ b,← s _ j,o])
    subst x
    exact a _ b (by rw [v _ b,neg_eq_self.mp o]; norm_num)
  have B : S ⊆ (f '' disk) ∪ ((fun w ↦ -f w) '' disk) := by
    intro x j
    obtain ⟨z,b,q⟩ := m j
    have i : (f z)^2 = x^2 := add_right_cancel ((s _ b).trans q)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp i with o|o
    · exact .inl ⟨_,b,o⟩
    exact .inr ⟨z,b,by simp [o]⟩
  by_cases b : (S ∩ f '' disk).Nonempty
  · exact ⟨f,u,k.subset_left_of_subset_union u.source_open d.source_open D B b⟩
  exact ⟨_,d,fun _ v ↦ (B v).resolve_left (fun q ↦ b ⟨_,v,q⟩)⟩

public lemma start (c : ℂ) (p : 0 < R) (s : S ⊆ ball 0 R) :
    ∃ φ, Chart c R 0 φ φ ∧ S ⊆ φ '' disk ∧ ‖deriv φ 0‖ = 1024*R := by
  let φ := fun z : ℂ ↦ ((1024*R:ℝ):ℂ)*z
  have a : 0 < 1024*R := by positivity
  have b := Complex.ofReal_ne_zero.mpr a.ne'
  have d : Univalent.Sheet φ :=
    ⟨fun _ _ ↦ analyticAt_const.mul analyticAt_id,fun _ _ _ _ e ↦ mul_left_cancel₀ b e⟩
  refine ⟨φ,⟨d,by simp [φ],?_,d,fun _ _ ↦ rfl⟩,?_,?_⟩
  · intro z t
    rw [mem_ball_zero_iff,show φ z = _ * z from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg a.le]
    exact mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp t)
  · intro z t
    refine ⟨z/((1024*R:ℝ):ℂ),mem_ball_zero_iff.mpr ?_,mul_div_cancel₀ _ b⟩
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg a.le,div_lt_one a]
    linarith [mem_ball_zero_iff.mp (s t)]
  rw [show deriv φ 0 = _ from ((hasDerivAt_id' (0:ℂ)).const_mul ((1024*R:ℝ):ℂ)).deriv,
    mul_one,Complex.norm_real,Real.norm_of_nonneg a.le]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
