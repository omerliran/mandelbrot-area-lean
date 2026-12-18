module

public import MandelbrotArea.RescaleCoherent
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
# Height determines the vertical colors of blocked points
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

/-- The two horizontal colors represent a proposed separation inside
the clear set. The other two colors are assigned by lift height. -/
public structure Coloring (S : Set ℂ) (r : ℝ) (P : ℂ → Prop) (X : ℂ → Paint) : Prop where
  start : ∀ z, X z = west ↔ OpenLane S r z ∧ P z
  stop : ∀ z, X z = east ↔ OpenLane S r z ∧ ¬P z
  low : ∀ z, X z = floor → Below S r z
  high : ∀ z, X z = roof → Above S r z

public theorem color (d : ∀ z, ¬OpenLane S r z → Above S r z ∨ Below S r z) (P : ℂ → Prop) :
    ∃ X, Coloring S r P X := by
  have h (z) : ∃ u : Paint, (u = west ↔ OpenLane S r z ∧ P z) ∧
      (u = east ↔ OpenLane S r z ∧ ¬P z) ∧ (u = floor → Below S r z) ∧
        (u = roof → Above S r z) := by
    by_cases t : OpenLane S r z
    · by_cases v : P z
      · exact ⟨west,by simp [t,v]⟩
      exact ⟨east,by simp [t,v]⟩
    rcases d z t with a|b
    · exact ⟨roof,by simp [a,t]⟩
    exact ⟨floor,by simp [b,t]⟩
  choose X u v w y using h
  exact ⟨X,u,v,w,y⟩

namespace Coloring
variable {X : ℂ → Paint} (col : Coloring S r P X)
include col

public lemma compatible (s : Coherent S M ε) (d : 3*r ≤ ε)
    (p : dist z w ≤ 1) (q : dist (exp z) (exp w) ≤ r)
    (g : OpenLane S r z → OpenLane S r w → (P z ↔ P w)) : Compatible (X z) (X w) := by
  refine ⟨fun a b ↦ ?_,fun a b ↦ ?_,fun a b ↦ ?_,fun a b ↦ ?_⟩
  · obtain ⟨u,y⟩ := (col.start _).mp a
    obtain ⟨v,j⟩ := (col.stop _).mp b
    exact j ((g u v).mp y)
  · obtain ⟨u,y⟩ := (col.stop _).mp a
    obtain ⟨v,j⟩ := (col.start _).mp b
    exact y ((g u v).mpr j)
  · exact split_height s d (col.high _ a) (col.low _ b) p q
  exact split_height s d (col.high _ b) (col.low _ a) ((dist_comm _ _).trans_le p)
    ((dist_comm _ _).trans_le q)

public lemma bottom (s : Coherent S M ε) (k : M+1 ≤ R) (h : z.im = -R) :
    X z ≠ roof := by
  intro q
  obtain ⟨x,u,_,y⟩ := col.high _ q
  linarith only [h,k,y,(abs_le.mp ((Complex.abs_im_le_norm x).trans (s.bound _ u))).1]

public lemma top (s : Coherent S M ε) (k : M+1 ≤ R) (h : z.im = R) :
    X z ≠ floor := by
  intro q
  obtain ⟨x,u,_,y⟩ := col.low _ q
  linarith only [h,k,y,(abs_le.mp ((Complex.abs_im_le_norm x).trans (s.bound _ u))).2]

end Coloring

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
