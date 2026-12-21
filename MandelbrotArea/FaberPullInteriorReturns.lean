module

public import MandelbrotArea.FaberPullInteriorBounds
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# At a recurrent interior point late returns have bounded derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Renorm.Recurrence
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- Recurrence of a dynamical point, without a specified subsequence. -/
@[expose] public def Returns (c x : ℂ) : Prop :=
  ∀ U ∈ 𝓝 x, ∀ N : ℕ, ∃ n ≥ N, (quad c)^[n] x ∈ U

public lemma Returns.forward (h : Returns c x) (m : ℕ) : Returns c ((quad c)^[m] x) := by
  intro U u N
  have d := (iterate_entire c m _ (mem_univ x)).continuousAt
  obtain ⟨n,b,l⟩ := h _ (d.preimage_mem_nhds u) N
  refine ⟨n,b,?_⟩
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]
  exact l

public lemma chain (c x : ℂ) (i j : ℕ) :
    ‖deriv ((quad c)^[j+i]) x‖ =
      ‖deriv ((quad c)^[j]) ((quad c)^[i] x)‖ * ‖deriv ((quad c)^[i]) x‖ := by
  rw [iterate_add,deriv_comp _ (iterate_entire c j _ (mem_univ _)).differentiableAt
    (iterate_entire c i _ (mem_univ _)).differentiableAt,norm_mul]

/-- A neighborhood witnessing the simultaneous derivative bound for every return. -/
public lemma return_region (h : x ∈ interior (body c)) :
    ∃ U ∈ 𝓝 x, ∀ n : ℕ, (quad c)^[n] x ∈ U → ‖deriv ((quad c)^[n]) x‖ ≤ 2 := by
  let d := fun n : ℕ ↦ ‖deriv ((quad c)^[n]) x‖
  let L := ⨆ n, d n
  obtain ⟨B,_,b⟩ := interior_deriv h
  have m : BddAbove (range d) := ⟨B,forall_mem_range.mpr b⟩
  have l (i) : d i ≤ L := le_ciSup m i
  have p : 0 < L := lt_of_lt_of_le (by simp [d] : 0 < d 0) (l 0)
  obtain ⟨j,a⟩ := exists_lt_of_lt_ciSup (f:=d) (show L/2 < L by linarith)
  have v := (iterate_entire c j x (mem_univ _)).deriv.continuousAt.norm
  let U := {z | L/2 < ‖deriv ((quad c)^[j]) z‖}
  have q : U ∈ 𝓝 x := v (lt_mem_nhds a)
  refine ⟨U,q,fun n b ↦ ?_⟩
  by_contra! u
  have e : L/2 < ‖deriv ((quad c)^[j]) ((quad c)^[n] x)‖ := b
  have y := mul_lt_mul_of_pos_right e (show 0 < ‖deriv ((quad c)^[n]) x‖ by linarith)
  rw [← chain] at y
  have t : ‖deriv ((quad c)^[j+n]) x‖ ≤ L := l _
  linarith only [t,y,mul_lt_mul_of_pos_left u p]

public lemma Returns.late (h : Returns c x) (v : x ∈ interior (body c))
    (p : 0 < r) (N : ℕ) :
    ∃ n ≥ N, dist ((quad c)^[n] x) x < r ∧ ‖deriv ((quad c)^[n]) x‖ ≤ 2 := by
  obtain ⟨U,q,k⟩ := return_region v
  obtain ⟨n,u,d,e⟩ := h _ (inter_mem (ball_mem_nhds x p) q) N
  exact ⟨n,u,d,k n e⟩
end
end MandelbrotArea.Faber.Pull
