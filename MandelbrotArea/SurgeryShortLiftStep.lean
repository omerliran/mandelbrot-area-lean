module

public import MandelbrotArea.SurgeryShortLiftSkip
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
# Three alternatives at a single step of a short lift
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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

public lemma next (G : Pullback c y i R g) (b : g 0 = (quad c)^[n-i] z)
    (h : i < n) (w : c ∉ g '' disk) : Along c y z n (i+1) R := by
  apply Backward.advance G _ w
  rw [b,show n-i=n-(i+1)+1 by omega,iterate_succ_apply']

public lemma edge (G : Pullback c y i R g) (b : g 0 = (quad c)^[n-i] z)
    (h : i < n) (l : v ∈ disk) (e : g v = c) (p : 0 < ‖v‖) :
    Along c y z n (i+1) (dist (critical i c) y) := by
  rw [radius G l e]
  apply next (Backward.narrow G p (mem_ball_zero_iff.mp l)) _ h
  · rintro ⟨x,a,m⟩
    have t := Backward.inner p a
    have q := G.inj (mem_ball_zero_iff.mpr (t.trans (mem_ball_zero_iff.mp l))) l
      (m.trans e.symm)
    exact t.ne (congrArg norm q)
  simpa only [Backward.restrict,mul_zero] using b

public theorem step (G : Along c y z n i R) (j : i < k) (d : k ≤ n) (w : k ≤ i+m)
    (p : 0 < ε) (u : ε ≤ 1/8) (t : R ≤ L)
    (s : ∀ k < m, 4*R^2 < A*‖critical k c‖^2) :
    Stop c y z n ε L ∨ Along c y z n k (R*ε) ∨ Along c y z n (i+1) R ∨
      ∃ r, Along c y z n (i+1) r ∧ r < R ∧
        dist (critical i c) y < R ∧ (R-r)*‖dyn c i‖ < A := by
  obtain ⟨g,a,b⟩ := G
  by_cases h : c ∈ g '' disk
  case neg => exact Or.inr (Or.inr (Or.inl (next a b (by omega) h)))
  obtain ⟨v,l,e⟩ := h
  rcases le_or_gt ‖v‖ ε with r|r
  · exact Or.inl (stop a b (by omega) l e r (by linarith only [u]) t)
  rcases le_or_gt A ((R-dist (critical i c) y)*‖dyn c i‖) with f|f
  · exact Or.inr (Or.inl (skip a b l e p u r f s j.le d w))
  have D : dist (critical i c) y < R := by
    rw [radius a l e]
    exact mul_lt_of_lt_one_right a.pos (mem_ball_zero_iff.mp l)
  exact Or.inr (Or.inr (Or.inr ⟨_,edge a b (by omega) l e (p.trans r),D,D,f⟩))

end ShortLift

end
end MandelbrotArea.Periods.Surgery
