module

public import MandelbrotArea.RescaleHeight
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
# Separated obstructions on the logarithmic plane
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

/-- Logarithms of the moving ratios, with a single branch on each
cluster. Include zero for the point at infinity. -/
public structure Coherent (S : Set ℂ) (M ε : ℝ) : Prop where
  zero : (0:ℂ) ∈ S
  bound : ∀ x ∈ S, ‖x‖ ≤ M
  close : ∀ x ∈ S, ∀ y ∈ S, dist (exp x) (exp y) < ε → dist x y ≤ 1

@[expose] public def OpenLane (S : Set ℂ) (r : ℝ) (z : ℂ) :=
  ∀ x ∈ S, r ≤ dist (exp z) (exp x)

@[expose] public def Above (S : Set ℂ) (r : ℝ) (z : ℂ) :=
  ∃ x ∈ S, dist (exp z) (exp x) < r ∧ 5 < z.im-x.im

@[expose] public def Below (S : Set ℂ) (r : ℝ) (z : ℂ) :=
  ∃ x ∈ S, dist (exp z) (exp x) < r ∧ z.im-x.im < 1

public lemma im_gap (h : dist z x ≤ 1) : z.im-x.im ≤ 1 := by
  have l := (Complex.abs_im_le_norm (z-x)).trans ((dist_eq_norm z x).symm.trans_le h)
  rw [Complex.sub_im] at l
  exact (abs_le.mp l).2

public lemma split_height (s : Coherent S M ε) (d : 3*r ≤ ε)
    (h : Above S r z) (k : Below S r w) (p : dist z w ≤ 1)
    (t : dist (exp z) (exp w) ≤ r) : False := by
  obtain ⟨x,b,v,y⟩ := h
  obtain ⟨u,f,l,q⟩ := k
  have j : dist (exp u) (exp x) < ε := by
    linarith only [d,t,v,l,dist_triangle_left (exp u) (exp x) (exp z),
      dist_triangle_right (exp z) (exp u) (exp w),dist_comm (exp w) (exp u)]
  linarith only [y,q,im_gap p,im_gap (s.close _ f _ b j)]

public lemma separation (M : ℝ) (v : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.exp (-M)/4 ∧ 3*r ≤ ε ∧
      ∀ {S}, Coherent S M ε → ∀ z, ¬OpenLane S r z → Above S r z ∨ Below S r z := by
  obtain ⟨d,p,t⟩ := vertical M
  let r := min d (min (Real.exp (-M)/4) (ε/3))
  have k : r ≤ ε/3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,by unfold r;positivity,(min_le_right _ _).trans (min_le_left _ _),
    by linarith only [k],?_⟩
  intro S s z h
  unfold OpenLane at h
  push Not at h
  obtain ⟨x,a,b⟩ := h
  rcases t z x (s.bound _ a) (b.trans_le (min_le_left _ _)) with y|y
  · exact Or.inr ⟨_,a,b,y⟩
  exact Or.inl ⟨_,a,b,y⟩

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
