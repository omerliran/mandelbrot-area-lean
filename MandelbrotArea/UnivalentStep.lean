module

public import MandelbrotArea.CriticalShrinking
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
# Connected pullbacks until the first critical passage

When the critical value is absent from an inverse chart, two
disjoint open images of the unit disk cover its quadratic preimage.
A connected set belongs to just one of the images.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

@[expose] public def Lift (c y : ℂ) (n : ℕ) (r : ℝ) (S : Set ℂ) :=
  ∃ g, Pullback c y n r g ∧ S ⊆ g '' disk

public lemma lift_zero (p : 0 < r) (m : S ⊆ ball y r) : Lift c y 0 r S := by
  refine ⟨fun z ↦ y+(r:ℂ)*z,⟨p,fun _ _ ↦ analyticAt_const.add
    (analyticAt_const.mul analyticAt_id),fun _ _ ↦ rfl⟩,fun x b ↦ ⟨(x-y)/(r:ℂ),
      mem_ball_zero_iff.mpr ?_,?_⟩⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p,← dist_eq_norm]
    exact mem_ball.mp (m b)
  dsimp only
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]

public lemma lift_open (p : Pullback c y n r g) : IsOpen (g '' disk) :=
  (DiskMap.of_bij p.ana ⟨mapsTo_image _ _,p.inj,surjOn_image _ _⟩).openImage
    _ isOpen_ball Subset.rfl

public theorem lift_step (p : Pullback c y n r g) (e : c ∉ g '' disk)
    (k : IsPreconnected S) (m : MapsTo (quad c) S (g '' disk)) :
    Lift c y (n+1) r S := by
  have h : AnalyticOnNhd ℂ (fun z ↦ g z-c) disk :=
    fun z u ↦ (p.ana _ u).sub analyticAt_const
  have a (w) (d : w ∈ disk) : g w-c ≠ 0 := fun b ↦ e ⟨w,d,sub_eq_zero.mp b⟩
  obtain ⟨f,l,_,v⟩ := h.exists_root a (n:=2) (by decide)
  have s (w) (d : w ∈ disk) : quad c (f w) = g w := by rw [quad,← v _ d,sub_add_cancel]
  have t (w) (d : w ∈ disk) : quad c (-f w) = g w := by rw [quad,neg_sq]; exact s w d
  have u : Pullback c y (n+1) r f := ⟨p.pos,l,
    fun z b ↦ by rw [iterate_succ_apply,s _ b,p.solves _ b]⟩
  have d : Pullback c y (n+1) r (fun w ↦ -f w) := ⟨p.pos,fun w b ↦ (l _ b).neg,
    fun z b ↦ by rw [iterate_succ_apply,t _ b,p.solves _ b]⟩
  have D : Disjoint (f '' disk) ((fun w ↦ -f w) '' disk) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,j,rfl⟩ ⟨z,b,o⟩
    change -f z = f x at o
    have E := p.inj b j (by rw [← t _ b,← s _ j,o])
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
  · exact ⟨f,u,k.subset_left_of_subset_union (lift_open u) (lift_open d) D B b⟩
  exact ⟨_,d,fun _ v ↦ (B v).resolve_left (fun q ↦ b ⟨_,v,q⟩)⟩

end
end MandelbrotArea.Periods.Renorm.Contraction
