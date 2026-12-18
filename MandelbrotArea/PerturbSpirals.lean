module

public import MandelbrotArea.PerturbWeighted
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Interpolation on finitely many orbits that approach distinct limits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

variable {T U : Set ℂ} {Q A D : ℂ → ℂ}

variable {ι : Type*} [Finite ι] {X : ι → ℕ → ℂ} {p : ι → ℂ}

public structure Spirals (S : Set ℂ) (X : ι → ℕ → ℂ) (p : ι → ℂ) : Prop where
  cover : S = ⋃ i, range (X i)
  zero : 0 ∈ S
  bound : ∀ x ∈ S, ‖x‖ ≤ 5
  inject : ∀ i, Injective (X i)
  approach : ∀ i, Approach (X i) (p i)
  distinct : Injective p
  avoid : ∀ i, p i ∉ S
  apart : ∀ i j, i ≠ j → Disjoint (range (X i)) (range (X j))

namespace Spirals
variable (h : Spirals S X p)
include h

omit [Finite ι] in
public lemma member (i : ι) : range (X i) ⊆ S :=
  h.cover ▸ subset_iUnion (fun i ↦ range (X i)) i

public lemma exception {B : ℂ → Prop} (b : ∀ i, ∀ᶠ n in atTop, ¬ B (X i n)) :
    {x | x ∈ S ∧ B x}.Finite := by
  choose N f using fun i ↦ eventually_atTop.mp (b i)
  refine (finite_iUnion (fun i ↦ (finite_Iio (N i)).image (X i))).subset ?_
  rintro x ⟨hx,v⟩
  rw [h.cover] at hx
  obtain ⟨i,⟨n,rfl⟩⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,n,lt_of_not_ge (fun a ↦ f i n a v),rfl⟩

public lemma control (q : Simple (insert 0 (range p)) Q) :
    Weight S Q ∧ Gap Q S S := by
  have z (i : ι) : Q (p i) = 0 := (q.zero _).mpr (mem_insert_of_mem _ (mem_range_self _))
  refine ⟨⟨h.bound,q.ana,fun r v ↦ h.exception (fun i ↦ ?_)⟩,?_⟩
  · have t := ((q.ana _ (mem_univ (p i))).continuousAt.tendsto.comp (h.approach i).limit).norm
    rw [z,norm_zero] at t
    exact (t.eventually_lt_const v).mono (fun _ l ↦ l.not_ge)
  · rw [h.cover]
    apply Gap.family
    intro i j
    by_cases e : i = j
    · subst j;exact (h.approach i).gap (h.inject i) q.ana (z i)
    have d : Disjoint (insert (p i) (range (X i))) (insert (p j) (range (X j))) := by
      apply disjoint_left.mpr
      rintro x (a|a) (b|b)
      · exact e (h.distinct (Eq.trans (Eq.symm a) b))
      · exact h.avoid i (a ▸ h.member j b)
      · exact h.avoid j (b ▸ h.member i a)
      · exact disjoint_left.mp (h.apart i j e) a b
    exact (Gap.cross q.ana (h.approach i).limit.isCompact_insert_range
      (h.approach j).limit.isCompact_insert_range d).mono (subset_insert _ _) (subset_insert _ _)

public theorem approximate [Nonempty ι] (v : V 0 = 0)
    (d : ∀ i, ∃ u b : ℂ, Tendsto (fun n ↦ (V (X i n)-u)/(X i n-p i)) atTop (𝓝 b)) :
    Approximable S V := by
  classical
  choose A D t using d
  let T := insert (0:ℂ) (range p)
  have f : T.Finite := (finite_range p).insert _
  obtain ⟨Q,q⟩ := vanisher f
  obtain ⟨w,g⟩ := h.control q
  let L := fun x ↦ if x = (0:ℂ) then 0 else A (invFun p x)
  obtain ⟨P,a,e,b⟩ := interpolate f L (D ∘ invFun p)
  have y := (q.zero 0).mpr (mem_insert _ _)
  apply w.approx g h.zero y v a
  · intro x hx z
    have u := (q.zero x).mp z
    rw [e u]
    rcases mem_insert_iff.mp u with rfl|⟨i,rfl⟩
    · simp [v,L]
    · exact (h.avoid i hx).elim
  intro r u
  apply h.exception
  intro i
  have m : p i ∈ T := mem_insert_of_mem _ (mem_range_self i)
  have z : p i ≠ 0 := fun eq ↦ h.avoid i (eq ▸ h.zero)
  have c : Tendsto (fun n ↦ (V (X i n) - P (p i))/(X i n-p i)) atTop (𝓝 (deriv P (p i))) := by
    rw [e m,b m]
    simpa only [L,ite_eq_right z,comp_apply,leftInverse_invFun h.distinct i] using t i
  exact ((h.approach i).relative (a _ (mem_univ _)) (q.ana _ (mem_univ _))
    ((q.zero _).mpr m) (q.deriv _ m) c u).mono (fun _ k ↦ k.not_gt)

end Spirals

end
end MandelbrotArea.Periods.Perturbation
