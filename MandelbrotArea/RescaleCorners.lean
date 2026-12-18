module

public import MandelbrotArea.RescaleLane
public import MandelbrotArea.UniformOmissions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# Short connections at the ends of the crossing
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Growth.Grid Growth.Grid.Paint
variable {M η : ℝ} {P : ℂ → Prop}

namespace Crossing
variable {V : Set ℂ}

public lemma mono (h : Crossing S δ a z) (e : S ⊆ U) :
    Crossing U δ a z :=
  fun P p j ↦ h P p (fun _ t _ u ↦ j _ (e t) _ (e u))

public lemma enlarge (h : Crossing S δ a z) (e : δ ≤ ε) :
    Crossing S ε a z :=
  fun P p j ↦ h P p (fun _ t _ u v ↦ j _ t _ u (v.trans e))

public lemma reverse (h : Crossing S δ a z) : Crossing S δ z a := by
  intro P p l
  by_contra v
  apply h (fun x ↦ ¬P x) v _ p
  exact fun x t y k d u w ↦ u (l _ k _ t ((dist_comm y x).trans_le d) w)

public lemma convex (h : Convex ℝ V) (e : V ⊆ S) (p : 0 < δ)
    (u : a ∈ V) (v : z ∈ V) : Crossing S δ a z := by
  intro P y l
  obtain ⟨m,t⟩ := span_covers 0 (dist a z/δ)
  apply Punctures.travel (P:=fun _ ↦ P) h u p y _ v ((div_le_iff₀' p).mp t)
  intro i x b w j d o
  exact l _ (e b) _ (e j) ((dist_comm x w).trans_le (d.trans
    (mul_le_of_le_one_right p.le (by linarith only [Punctures.step_small (0+i)])))) o

public lemma near (s : Coherent S M ε) (u : Represents S U)
    (p : 0 < δ) (h : 2 ≤ A) (t : 0 < b) (g : b ≤ 1)
    (k : 2*b ≤ Real.exp (-M)/(1+Real.exp M)) (j : a = 0 ∨ a = 1)
    (m : η ≤ b) (w : dist z a ≤ b) : Crossing (accessible U A η) δ a z := by
  refine convex (convex_closedBall a b) ?_ p (mem_closedBall_self t.le) (mem_closedBall.mpr w)
  intro x y
  have l := mem_closedBall.mp y
  have d : ‖a‖ ≤ 1 := by rcases j with rfl|rfl <;> simp
  constructor
  · have f := dist_triangle x a 0
    rw [dist_zero_right,dist_zero_right] at f
    linarith only [h,f,d,l,g]
  intro v i
  have r := marked s u i
  have q : 2*b ≤ dist v a :=
    k.trans (by rcases j with rfl|rfl;exact r.1;exact r.2)
  linarith only [m,q,l,dist_triangle_left v a x,dist_comm v x,dist_comm a x]
end Crossing

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
