module

public import MandelbrotArea.PerturbSpikes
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
# Separation estimates on finite unions of compact sets
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

variable {T U : Set ℂ} {Q A D : ℂ → ℂ}

@[expose] public def Gap (Q : ℂ → ℂ) (S T : Set ℂ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ x ∈ S, ∀ y ∈ T, x ≠ y → ‖Q x‖ ≤ K * ‖x-y‖

namespace Gap

public lemma mono (h : Gap Q S T) {E : Set ℂ} (i : U ⊆ S) (j : E ⊆ T) :
    Gap Q U E := by
  obtain ⟨K,k,h⟩ := h
  exact ⟨K,k,fun x hx y hy ↦ h x (i hx) y (j hy)⟩

public lemma cross (h : AnalyticOnNhd ℂ Q univ) (s : IsCompact S) (t : IsCompact T)
    (w : Disjoint S T) : Gap Q S T := by
  obtain ⟨C,c⟩ := s.exists_bound_of_continuousOn (h.continuousOn.mono (subset_univ _))
  have m : ContinuousOn (fun z : ℂ × ℂ ↦ ‖z.1-z.2‖) (S ×ˢ T) :=
    (continuous_fst.sub continuous_snd).norm.continuousOn
  obtain ⟨r,p,b⟩ := (s.prod t).exists_forall_le' m (a:=0) (fun z hz ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun v ↦ disjoint_left.mp w hz.1 (v.symm ▸ hz.2))))
  refine ⟨(1+|C|)/r,by positivity,fun x hx y hy _ ↦ ?_⟩
  have f : r ≤ ‖x-y‖ := b (x,y) ⟨hx,hy⟩
  refine (c x hx).trans ((le_abs_self C).trans ?_)
  refine (show |C| ≤ (1+|C|)/r*r by rw [div_mul_cancel₀ _ p.ne'];linarith).trans ?_
  exact mul_le_mul_of_nonneg_left f (by positivity)

public lemma finite (t : T.Finite) (Q : ℂ → ℂ) : Gap Q T T := by
  let P := fun z : ℂ × ℂ ↦ ‖Q z.1‖/‖z.1-z.2‖
  obtain ⟨K,k⟩ := ((t.prod t).image P).exists_le
  refine ⟨1+|K|,by positivity,fun x hx y hy d ↦ ?_⟩
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr d))).mp
  exact (k _ ⟨(x,y),⟨hx,hy⟩,rfl⟩).trans (by linarith [le_abs_self K])

public lemma union (s : Gap Q S S) (t : Gap Q T T) (u : Gap Q S T)
    (v : Gap Q T S) : Gap Q (S ∪ T) (S ∪ T) := by
  obtain ⟨A,a,l⟩ := s
  obtain ⟨B,b,m⟩ := t
  obtain ⟨C,c,n⟩ := u
  obtain ⟨D,d,o⟩ := v
  refine ⟨A+B+C+D,by positivity,?_⟩
  rintro x (x'|x') y (y'|y') e
  · exact (l x x' y y' e).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact (n x x' y y' e).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact (o x x' y y' e).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact (m x x' y y' e).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

public lemma family {ι : Type*} [Finite ι] {U : ι → Set ℂ}
    (p : ∀ i j, Gap Q (U i) (U j)) : Gap Q (⋃ i, U i) (⋃ i, U i) := by
  unfold Gap at p
  choose K _ e using p
  obtain ⟨B,b⟩ := Finite.exists_le (fun ij : ι × ι ↦ K ij.1 ij.2)
  refine ⟨1+|B|,by positivity,?_⟩
  intro x hx y hy d
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  obtain ⟨j,hy⟩ := mem_iUnion.mp hy
  have k : K i j ≤ B := b (i,j)
  exact (e i j x hx y hy d).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (norm_nonneg _))

end Gap

end
end MandelbrotArea.Periods.Perturbation
