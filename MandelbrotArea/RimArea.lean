module

public import MandelbrotArea.CuspDistance
public import MandelbrotArea.StringCount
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
# Area packing near the unit circle
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

open Rigidity.Moving

variable {I : Finset ℕ} {X : ℕ → ℂ} {A : ℕ → ℝ}

public structure Spaced (I : Finset ℕ) (X : ℕ → ℂ) : Prop where
  inside : ∀ i ∈ I, ‖X i‖ < 1
  apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2 * width (X i) ≤ dist (X i) (X j)

namespace Spaced

variable (h : Spaced I X)
include h

public lemma restrict {J : Finset ℕ} (b : J ⊆ I) : Spaced J X :=
  ⟨fun i m ↦ h.inside i (b m),fun i m j k ↦ h.apart i (b m) j (b k)⟩

public lemma disks (m : i ∈ I) (k : j ∈ I) (l : i ≠ j) :
    Disjoint (ball (X i) (width (X i))) (ball (X j) (width (X j))) := by
  apply Set.disjoint_left.mpr
  intro z u v
  have a := h.apart j k i m l.symm
  rw [dist_comm] at a
  linarith only [a,h.apart i m j k l,mem_ball.mp u,mem_ball.mp v,dist_triangle_left (X i) (X j) z]

public lemma nonneg (l : i ∈ I) : 0 ≤ width (X i) := by
  unfold width; linarith only [h.inside i l]

public lemma upper (l : i ∈ I) : ‖X i‖ + width (X i) ≤ 1 := by
  unfold width; linarith only [h.inside i l]

public lemma mass : ∑ i ∈ I, width (X i) ^ 2 ≤ 1 := by
  simpa only [one_pow] using radii_area (X:=X) (u:=fun i ↦ width (X i)) zero_le_one
    (fun _ m ↦ h.nonneg m) (fun _ m ↦ h.upper m) (fun _ m _ k l ↦ h.disks m k l.ne)

public theorem rim (p : 0 ≤ b) (u : b ≤ 1/4) (f : ∀ i ∈ I, 1-‖X i‖ ≤ b) :
    ∑ i ∈ I, width (X i) ^ 2 ≤ 4*b := by
  let k := I.sup id + 1
  have w : I.sup id < k := Nat.lt_succ_self _
  have v (i : ℕ) (l : i ∈ I) : i < k := lt_of_le_of_lt (Finset.le_sup
    (f:=id) (show i ∈ I from l)) w
  have t : k ∉ I := fun hk ↦ (v k hk).false
  let Y := fun i ↦ if i=k then (0:ℂ) else X i
  let s := fun i ↦ if i=k then 1-2*b else width (X i)
  have m := radii_area (I:=insert k I) (X:=Y) (u:=s) zero_le_one (by
    intro i l
    rcases Finset.mem_insert.mp l with rfl|l
    · simp [s]; linarith
    simpa [s,(v i l).ne] using h.nonneg l) (by
    intro i l
    rcases Finset.mem_insert.mp l with rfl|l
    · simp [s,Y]; linarith
    simpa [s,Y,(v i l).ne] using h.upper l) (by
    intro i l j y z
    have g : i ∈ I := (Finset.mem_insert.mp l).resolve_left (fun e ↦ by
      subst i
      rcases Finset.mem_insert.mp y with rfl|e
      · omega
      exact (v j e).not_ge z.le)
    rcases Finset.mem_insert.mp y with rfl|e
    · simp only [Y,s,ite_eq_left,ite_eq_right z.ne]
      apply Set.disjoint_left.mpr
      intro x d a
      rw [mem_ball_zero_iff] at a
      have n := mem_ball.mp d
      unfold width at n
      linarith only [n,a,f i g,p,norm_sub_norm_le (X i) x,dist_comm x (X i),dist_eq_norm (X i) x]
    simpa [s,Y,(v i g).ne,(v j e).ne] using h.disks g e z.ne)
  rw [Finset.sum_insert t] at m
  have e : ∑ i ∈ I, s i ^ 2 = ∑ i ∈ I, width (X i) ^ 2 :=
    Finset.sum_congr rfl fun i l ↦ by simp [s,(v i l).ne]
  rw [e,show s k = 1-2*b by simp [s]] at m
  linarith only [m,sq_nonneg b]

end Spaced

end
end MandelbrotArea.Univalent.Punctured
