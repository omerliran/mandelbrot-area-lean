module

public import MandelbrotArea.PeriodicLabels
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Periodic orbits which stay in the neighborhood of a level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

namespace Labels
variable {W : ℕ → Set ℂ} (d : Labels c q U W)
include d

public lemma follows (h : ∀ k, point c z k ∈ tube c q W) (p : i < q) (v : z ∈ W i) (n : ℕ) :
    point c z n ∈ W ((n+i)%q) := by
  induction n with
  | zero => rw [zero_add,Nat.mod_eq_of_lt p]; exact v
  | succ n ih =>
    obtain ⟨k,l,b,t⟩ := mem_iUnion₂.mp (h n)
    have e := d.unique k (Finset.mem_range.mp l) _ (Nat.mod_lt _ d.pos) _ b ih
    subst k
    rw [point_step,show n.succ+i = 1+(n+i) by omega,← Nat.add_mod_mod]
    exact t

public lemma center (h : ∀ k, point c z k ∈ tube c q W) :
    ∃ i ≤ q, point c z i ∈ W 0 := by
  obtain ⟨j,b,v,_⟩ := mem_iUnion₂.mp (h 0)
  have p := Finset.mem_range.mp b
  refine ⟨q-j,by omega,?_⟩
  simpa only [Nat.sub_add_cancel p.le,Nat.mod_self] using d.follows h p v (q-j)

public lemma centered (h : ∀ k, point c z k ∈ tube c q W) (v : z ∈ W 0) :
    z ∈ filled ((quad c)^[q]) U := by
  intro n
  have a := d.follows h d.pos v (q*n)
  rw [add_zero,Nat.mul_mod_right,point,iterate_mul] at a
  exact d.central a

public theorem trapped (h : ∀ k, point c z k ∈ tube c q W) (p : 0 < n)
    (e : IsPeriodicPt (quad c) n z) :
    q ∣ n ∧ z ∈ tower c q U := by
  obtain ⟨i,l,u⟩ := d.center h
  have v (k) : point c (point c z i) k ∈ tube c q W := by
    rw [point,point,← iterate_add_apply]
    exact h _
  have w := d.follows v d.pos u n
  rw [point,point,add_zero,(e.apply_iterate i).eq] at w
  refine ⟨Nat.dvd_of_mod_eq_zero (d.unique _ (Nat.mod_lt _ d.pos) 0 d.pos _ w u),?_⟩
  let j := n*q-i
  have b : j+i = n*q := Nat.sub_add_cancel (l.trans (Nat.le_mul_of_pos_left q p))
  have m := push (d.centered v u) j
  rw [point,← iterate_add_apply,b,(e.mul_const q).eq] at m
  exact ⟨j%q,Nat.mod_lt _ d.pos,m⟩

end Labels

end
end MandelbrotArea.Periods.Susceptibility
