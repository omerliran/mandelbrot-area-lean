module

public import MandelbrotArea.SheetControl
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
# Shrinking of all connected pullbacks at a strictly preperiodic parameter

The target disk is fixed before the tolerance is chosen. Connectivity
of the pullback, not a prior choice of a univalent branch, is enough.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {ε : ℝ}

public lemma isolated (h : ReturnJet.finiteCritical c) (y : ℂ) :
    ∃ r : ℝ, 0 < r ∧ Isolated c y r := by
  have k : (post c).Finite := h.subset (by
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,zero_start _ _⟩)
  obtain ⟨r,p,u⟩ := Metric.isOpen_iff.mp (k.sdiff (t:={y})).isClosed.isOpen_compl y
    (fun t ↦ t.2 rfl)
  refine ⟨r,p,fun i w ↦ ?_⟩
  by_contra e
  exact u w ⟨⟨i,rfl⟩,e⟩

public lemma test_point (o : Isolated c y r) (p : 0 < r) (v : 0 < d) :
    y+(r:ℂ)*(1/2:ℂ)^d ∉ post c := by
  rintro ⟨i,e⟩
  change critical i c = _ at e
  have w : critical i c ∈ ball y r := by
    rw [e,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (pow_lt_one₀ (norm_nonneg _) (by norm_num) v.ne')
  have a := (o i w).symm.trans e
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') (pow_ne_zero d (by norm_num)))
    (add_eq_left.mp a.symm)

public theorem disk_shrinking (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (o : Isolated c y r) (p : 0 < r) (b : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S, IsPreconnected S →
      MapsTo (fun z ↦ point c z n) S (ball y (r/4)) →
      ∀ x ∈ S, ∀ z ∈ S, dist x z < ε := by
  let B := 64*r/ε
  have u : 0 < B := by unfold B; positivity
  have l (d) (v : 0 < d) :=
    (finite_region h).large h.mem (test_point o p v) B u
  filter_upwards [l 1 one_pos,l 2 (by decide)] with n a₁ a₂ S k t x hx z hz
  have m : point c x n ∈ ball y r :=
    ball_subset_ball (by linarith : r/4 ≤ r) (t hx)
  obtain ⟨g,d,s,w⟩ := chart p e o m
  have v := s.single k t ⟨x,hx,w⟩
  have f := s.solves (1/2) (by norm_num [disk])
  have q : B < ‖mulAt c (g (1/2)) n‖ := by
    rcases s.degree with rfl|rfl
    · exact a₁ _ f
    · exact a₂ _ f
  have d : 64*‖deriv g (1/2)‖ < ε := by
    have j := mul_lt_mul_of_pos_right q (show 0 < ‖deriv g (1/2)‖ from
      pos_of_mul_pos_right (s.slope.symm ▸ p) (norm_nonneg _))
    rw [s.slope] at j
    unfold B at j
    field_simp at j
    linarith
  rw [dist_eq_norm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g 0) _).trans_lt
  rw [norm_sub_rev (g 0) z]
  linarith [s.bound (v hx),s.bound (v hz)]

public theorem shrinking_at (h : ReturnJet.finiteCritical c) (e : c ∉ centers) (y : ℂ) :
    ∃ R, 0 < R ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ S, IsPreconnected S →
        MapsTo (fun z ↦ point c z n) S (ball y R) →
        ∀ x ∈ S, ∀ z ∈ S, dist x z < ε := by
  obtain ⟨r,p,o⟩ := isolated h y
  exact ⟨r/4,by positivity,fun _ b ↦ disk_shrinking h e o p b⟩

end
end MandelbrotArea.Periods.Renorm.Expansion
