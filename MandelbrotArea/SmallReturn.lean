module

public import MandelbrotArea.SplitBound
public import MandelbrotArea.TwinReturns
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
Splitting a weak closest return into two earlier times
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {f : ℂ → ℂ} {S : Set ℂ}

variable {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

/-- An earlier controlled inverse for i+1 steps and a prefix of j+1 steps.
All bounds refer to the same two indices. -/
public structure SplitAt (c : ℂ) (n i j : ℕ) (ε K : ℝ) : Prop where
  sum : n+1 = (i+1)+(j+1)
  near : ‖critical n c‖/2 ≤ ‖critical i c‖
  outer : ‖critical i c‖ < 2048*‖critical n c‖
  pair : ∃ φ, Paired c i ε K φ
  slope : ‖dyn c (i+1)‖ * imbalance c n j ^ ε ≤ K
  cases : 1/1048576 ≤ ‖dyn c (i+1)‖ ∨
      64 * ‖critical n c‖ ≤ ‖critical i c‖ ∧
        24 * ‖critical n c‖^2 * ‖dyn c (j+1)‖ ≤ ‖critical j c‖^2 * ‖dyn c (n+1)‖

public lemma Paired.enlarge {W : ℝ} (h : Paired c i ε W φ) (l : W ≤ L) :
    Paired c i ε L φ := ⟨h.inv,h.bound.trans l,h.link⟩

public theorem Observation.split (s : InfiniteReturns c)
    (t : Observation c n R) (p : R = 2*‖critical n c‖) (e : Saving α C) (u : Short σ (1/16)) :
    ∃ i j, SplitAt c n i j (exponent α)
      (max (twinBound α C (1/16) σ) (splitBound α C σ)) := by
  obtain ⟨i,h,f,g,v,w,a,x⟩ := t.observe s e u
  let j := n-i-1
  have y : n = i+(j+1) := by unfold j; omega
  obtain ⟨φ,k⟩ := a.pair s e t.pos (by norm_num) u
  exact ⟨i,j,by omega,by linarith only [p,t.early i h],by linarith only [p,a.toVisit.near],
    ⟨φ,k.enlarge (le_max_left _ _)⟩,(a.split_bound s y p x e u).trans (le_max_right _ _),
    a.separate s y p x (t.early i h)⟩

@[expose] public def CloseAt (c : ℂ) (n : ℕ) :=
  ∀ j < n, ‖critical n c‖ ≤ 2*‖critical j c‖

/-- Uniform over every record and every visit within a factor of two of a record. -/
public theorem small_return :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ c, InfiniteReturns c → ∀ n, CloseAt c n →
      ‖dyn c (n+1)‖ < 1/8 → ∃ i j, SplitAt c n i j ε K := by
  obtain ⟨α,C,e⟩ := saving
  obtain ⟨σ,u⟩ := short_exists (by norm_num : 0 < (1:ℝ)/16)
  refine ⟨_,max (twinBound α C (1/16) σ) (splitBound α C σ),e.exponent_pos,
    (e.splitBound_pos u).trans_le (le_max_right _ _),?_⟩
  intro c s n v b
  have a : Observation c n (2*‖critical n c‖) :=
    ⟨by linarith only [norm_pos_iff.mpr (s.no_center n)],fun j l ↦ by linarith only [v _ l],b⟩
  exact a.split s rfl e u

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
