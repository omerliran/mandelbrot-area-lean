module

public import MandelbrotArea.SurgeryProductFlatPair
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# An arbitrarily flat short return in the absence of early target values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductFlat

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target

public lemma flat_at (b : 1 ≤ B)
    (t : 0 < T) (a : 16*B*T ≤ r) (v : 16384*B*r ≤ R)
    (x : dist (critical i c) y ≤ T) (z : dist (critical j c) y ≤ T)
    (p : 16*B*‖mulAt c (critical i c) (j-i)-1‖ < 1) (l : i < j)
    (u : Start c y (j-i+1) R) : LocalCubic.Target.Flat c y (j-i) r B := by
  have f := one_pos.trans_le b
  have g : T ≤ r := by
    linarith only [a,t,le_mul_of_one_le_left t.le b]
  have w := t.trans_le g
  have q : 2*T ≤ R := by
    linarith only [v,g,w,le_mul_of_one_le_left w.le b]
  have e : 0 < R := by linarith only [q,t]
  have W : Backward.Inverse c (critical j c) (critical i c) (j-i) (R/2) := by
    refine land (half_pos e) ?_ ?_
    · rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
    intro k k'
    linarith only [u k (by omega),dist_triangle (critical k c) (critical j c) y,q,z]
  refine LocalCubic.Target.flat b w (Nat.sub_pos_of_lt l)
    (by linarith only [v]) W p.le ?_ ?_
  · have z' : dist (critical i c) (critical j c) ≤ 2*T := by
      linarith only [x,z,dist_triangle_right (critical i c) (critical j c) y]
    linarith only [a,mul_le_mul_of_nonneg_left z' f.le]
  rw [dist_comm]
  exact x.trans g

public lemma Twins.flat (h : Twins c y n m T (16*B)) (b : 1 ≤ B)
    (t : 0 < T) (a : 16*B*T ≤ r) (v : 16384*B*r ≤ R)
    (u : Start c y m R) : ∃ k < m, LocalCubic.Target.Flat c y k r B := by
  obtain ⟨i,j,l,_,d,x,z,p⟩ := h
  exact ⟨j-i,d,flat_at b t a v x z p l (fun k u' ↦ u k (by omega))⟩

public lemma nearest (s : c ∉ attracting) (n : ℕ) :
    ∃ z ∈ zeros c n, 0 < dist z c ∧ ∀ y ∈ zeros c n, dist z c ≤ dist y c := by
  obtain ⟨Y,g⟩ := Span.nearest (proximity_pos s n) (gap_clear c n)
  exact ⟨_,g.member,dist_pos.mpr (sub_ne_zero.mp (g.nonzero (mem_ball_self g.pos))),g.least⟩

end ProductFlat

end
end MandelbrotArea.Periods.Surgery
