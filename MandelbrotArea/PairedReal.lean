module

public import MandelbrotArea.PairedControl
public import MandelbrotArea.RealResponse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Endpoint distances at a real renormalization period
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Distances
variable {x y X Y r s R S m p u M P U A B : ℝ} {j n : ℕ}

@[expose] public def RadialBound (q : ℕ) (a c K : ℝ) :=
  ∀ i < q, radial q i a ≤ K * radial q i c

@[expose] public def AllBounds (q : ℕ) (a c K : ℝ) :=
  ∀ i < q, ∀ j < q, sep q i j a ≤ K*sep q i j c ∧ opp q i j a ≤ K*opp q i j c

variable (w : Row c q)
include w

public lemma sign_match (u : 0 < i) (l : i < q) :
    0 < mark q i w.record.root * mark q i c := by
  obtain ⟨z,h,_⟩ := distinguished w
  rw [identify (at_center w.record.hit) l,identify h l,mul_comm]
  have k : realMark w.record.root w.record.root (q-i) = Q w.record.root (q-i) := by
    rw [realMark,← critical_eq,crit_Q,Nat.sub_add_cancel (by omega : 1 ≤ q-i),
      Complex.ofReal_re]
  rw [k]
  exact h.matching w (by omega) (by omega)

public theorem pairs (p : 1 ≤ K) (h : RadialBound q w.record.root c K) :
    AllBounds q w.record.root c (K^2) := by
  obtain ⟨z,u,_⟩ := distinguished w
  have r : Compare q w.record.root c K := ⟨p,fun _ ↦ sign_match w,h⟩
  exact fun _ l _ d ↦ r.all (at_center w.record.hit) u l d

public theorem one_iff : AllBounds q w.record.root c 1 ↔ RadialBound q w.record.root c 1 := by
  constructor
  · intro h i l
    have y := (h i l 0 w.pos).1
    rwa [(sep_zero _ _ _).1,(sep_zero _ _ _).1] at y
  intro h
  simpa using pairs w le_rfl h

public lemma end_bound (p : 1 ≤ K) (h : RadialBound q w.record.root c K) :
    |D q (q-1) w.record.root| ≤ K * |D q (q-1) c| :=
  Compare.derivative (C:=⟨p,fun _ ↦ sign_match w,h⟩) (by have := w.pos;omega)

end Distances

end
end MandelbrotArea.Rigidity.Segment
