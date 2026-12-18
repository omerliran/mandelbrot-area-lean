module

public import MandelbrotArea.LiftBudget
public import MandelbrotArea.CuspAccess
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Placing all marked inverse branches in a single disk
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

variable {I : Finset ℕ} {X V : ℕ → ℂ} {G : ℕ → ℂ → ℂ}

public structure Family (I : Finset ℕ) (c : ℂ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ) : Prop where
  sheet : ∀ i ∈ I, Sheet (G i)
  inside : ∀ i ∈ I, ‖V i‖ < 1
  ne : ∀ i ∈ I, V i ≠ 0
  common : ∀ i ∈ I, G i (V i) = c
  misses : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → G j 0 ∉ G i '' disk

namespace Family

variable (h : Family I c G V)
include h

public lemma avoids (m : i ∈ I) : c ≠ G i 0 := by
  intro e
  exact h.ne i m ((h.sheet i m).inj (mem_ball_zero_iff.mpr (h.inside i m))
    origin ((h.common i m).trans e))

public lemma distinct (m : i ∈ I) (l : j ∈ I) (a : i ≠ j) : G i 0 ≠ G j 0 :=
  fun e ↦ h.misses i m j l a ⟨_,origin,e⟩

public lemma probe_avoids (m : i ∈ I) (l : j ∈ I) (a : z ∈ disk) :
    G i (reach (V i) z) ≠ G j 0 := by
  have d := reach_mem (h.inside i m) a
  intro e
  by_cases k : i = j
  · subst j
    exact (mul_ne_zero (h.ne i m) (Complex.exp_ne_zero _)) ((h.sheet i m).inj d origin e)
  exact h.misses i m j l k ⟨_,d,e⟩

public lemma place (p : 0 < R) (d : ∀ i ∈ I, MapsTo (G i ∘ reach (V i)) disk (ball c R))
    (m : I.Nonempty) :
    ∃ X, Spaced I X ∧ ∀ i ∈ I, (1-‖V i‖)/128 ≤ 1-‖X i‖ := by
  let E := (fun i ↦ G i 0) '' (↑I : Set ℕ)
  let U := ball c R \ E
  have o : IsOpen U := isOpen_ball.sdiff ((I.finite_toSet.image _).isClosed)
  have t : c ∈ U := by
    refine ⟨mem_ball_self p,?_⟩
    rintro ⟨i,k,b⟩
    exact h.avoids k b.symm
  obtain ⟨ρ,v,y⟩ := Metric.isOpen_iff.mp o c t
  obtain ⟨k,b,u⟩ := I.exists_min_image (fun i ↦ step (V i)) m
  let r := 1-step (V k)/2
  obtain ⟨e,g⟩ := step_bounds (h.inside k b)
  have s : 0 < r := by unfold r; linarith
  have a : r < 1 := by unfold r; linarith
  obtain ⟨F,j,w⟩ := finite_avoidance s a v y p (fun _ l ↦ l.1)
  have f (i) (l : i ∈ I) :
      ∃ x, ‖x‖ ≤ 1-step (V i) ∧ ∀ j ∈ I, i ≠ j →
        16*dist (F x) (G i 0) ≤ dist (G i 0) (G j 0) := by
    have q := reach_mem (h.inside i l)
    obtain ⟨H,H',t'⟩ := j.lifts (G i ∘ reach (V i))
      (fun _ mz ↦ ((h.sheet i l).ana _ (q mz)).comp (reach_ana _ _ mz))
      (by rw [comp_apply,reach_zero,h.common i l]) (by
        intro z mz
        refine ⟨d i l mz,?_⟩
        rintro ⟨i',m',e'⟩
        exact h.probe_avoids l m' mz e'.symm)
    obtain ⟨z,mz,vz,rz⟩ := probe (h.inside i l)
    refine ⟨H z,(H'.shrink mz).trans_eq vz,?_⟩
    intro i' m' ne
    rw [t' z mz,comp_apply]
    exact near (h.sheet i l) (h.misses i l i' m' ne) rz
  choose! X L T using f
  have b' (i) (l : i ∈ I) : 1+‖X i‖ ≤ 2*r := by
    unfold r; linarith only [L i l,u i l]
  have m' (i) (l : i ∈ I) (z) (mz : z ∈ ball (0:ℂ) r) : F z ≠ G i 0 :=
    fun t ↦ (w mz).2 ⟨i,l,t.symm⟩
  refine ⟨X,⟨fun i l ↦ by linarith only [a,b' i l],?_⟩,fun i l ↦ ?_⟩
  · intro i mi j' mj ne
    exact separate_inner (h.distinct mi mj ne) j.ana (m' i mi) (m' j' mj) a (b' i mi)
      (T i mi j' mj ne) (T j' mj i mi ne.symm)
  change step (V i) ≤ _
  linarith only [L i l]

public lemma bounded : ∃ R : ℝ, 0 < R ∧ ∀ i ∈ I,
    MapsTo (G i ∘ reach (V i)) disk (ball c R) := by
  let r (i : ℕ) := ‖V i‖ * Real.exp (1-‖V i‖)
  have b (i) (k : i ∈ I) : r i < 1 := by
    unfold r
    rw [← lt_div_iff₀ (Real.exp_pos _),one_div,← Real.exp_neg]
    have e := Real.add_one_lt_exp (neg_ne_zero.mpr (sub_pos.mpr (h.inside i k)).ne')
    linarith only [e]
  let U (i : ℕ) := G i '' closedBall 0 (r i)
  have m (i) (k : i ∈ I) : IsCompact (U i) :=
    (isCompact_closedBall (0:ℂ) (r i)).image_of_continuousOn
      ((h.sheet i k).ana.continuousOn.mono (closedBall_subset_ball (b _ k)))
  obtain ⟨R,l⟩ := (I.finite_toSet.isCompact_biUnion m).isBounded.subset_ball c
  refine ⟨max 1 R,by positivity,fun i k z v ↦ ?_⟩
  apply ball_subset_ball (le_max_right _ R)
  apply l
  refine mem_iUnion₂.mpr ⟨i,k,reach (V i) z,?_,rfl⟩
  rw [mem_closedBall_zero_iff,reach,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,
    Complex.sub_re,Complex.one_re]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_pos (sub_pos.mpr (h.inside i k)) (Cut.right (mem_ball_zero_iff.mp v))]))
    (norm_nonneg _)

public theorem sum
    (v : 0 ≤ b) (u : b ≤ 1/4) (k : ∀ i ∈ I, 1-‖V i‖ ≤ b^2) :
    ∑ i ∈ I, loss (V i) ≤ 10^23*b := by
  rcases I.eq_empty_or_nonempty with rfl|m
  · rw [Finset.sum_empty]; positivity
  obtain ⟨R,p,d⟩ := h.bounded
  obtain ⟨X,f,w⟩ := h.place p d m
  exact f.sum v u h.inside k w

end Family

end
end MandelbrotArea.Univalent.Punctured
