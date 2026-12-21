module

public import MandelbrotArea.FaberPullStretch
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
# Inverse branches of a quadratic iterate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public structure Branch (c : ℂ) (n : ℕ) (w : ℂ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball w R)
  right : ∀ u ∈ ball w R, (quad c)^[n] (g u) = u

@[expose] public def Good (c : ℂ) (n : ℕ) (x : ℂ) (R : ℝ) : Prop :=
  ∃ g, Branch c n ((quad c)^[n] x) R g ∧ g ((quad c)^[n] x) = x

public lemma Branch.inj (h : Branch c n w R g) : InjOn g (ball w R) := by
  intro u a v b e
  exact (h.right u a).symm.trans ((congrArg ((quad c)^[n]) e).trans (h.right v b))

public lemma Branch.trim (h : Branch c n w R g) (b : ball z r ⊆ ball w R) :
    Branch c n z r g := ⟨h.analytic.mono b,fun u m ↦ h.right u (b m)⟩

public lemma Good.mono (h : Good c n x R) (b : r ≤ R) : Good c n x r := by
  obtain ⟨g,a,q⟩ := h
  exact ⟨g,a.trim (ball_subset_ball b),q⟩

public lemma Branch.inverse (h : Branch c n w R g) (m : z ∈ ball w R) :
    deriv ((quad c)^[n]) (g z) * deriv g z = 1 := by
  have b := ((iterate_entire c n _ (mem_univ _)).differentiableAt.hasDerivAt.comp z
    (h.analytic z m).differentiableAt.hasDerivAt)
  refine b.unique ((hasDerivAt_id z).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ball.mem_nhds m] with u t
  exact h.right u t

public lemma Branch.positive (h : Branch c n w R g) (m : z ∈ ball w R) :
    0 < ‖deriv g z‖ :=
  norm_pos_iff.mpr (right_ne_zero_of_mul (by rw [h.inverse m];exact one_ne_zero :
    deriv ((quad c)^[n]) (g z) * deriv g z ≠ 0))

public lemma Branch.at_critical (h : Branch c n w R g) (m : z ∈ ball w R) (v : g z = c) :
    z = critical n c ∧ deriv g z = (dyn c n)⁻¹ := by
  have a := h.inverse m
  rw [v,(Periods.state c c n).2.deriv] at a
  change dyn c n * deriv g z = 1 at a
  have p : dyn c n ≠ 0 := left_ne_zero_of_mul (a.symm ▸ one_ne_zero :
    dyn c n * deriv g z ≠ 0)
  exact ⟨by rw [← h.right z m,v,critical_eq],
    ((mul_eq_one_iff_inv_eq₀ p).mp a).symm⟩

public lemma Branch.cover (h : Branch c n w R g) :
    ball (g w) (R*‖deriv g w‖/4) ⊆ g '' ball w R :=
  koebe_quarter' h.analytic h.inj
end
end MandelbrotArea.Faber.Pull
