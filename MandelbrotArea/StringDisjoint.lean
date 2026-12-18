module

public import MandelbrotArea.StringSum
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sufficient condition for disjointness along a single inverse orbit

An overlap between the disks at times i and j propagates forward to
the last disk, at a time determined by j-i. Only the later image
needs to be shrunk when the corresponding preimage is close to zero.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

/-- Conditions on the retained fractions of the unit disk. -/
public structure Fractions (n : ℕ) (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (r : ℕ → ℝ) : Prop where
  earlier : ∀ i ∈ I, i < n
  pos : ∀ i ∈ I, 0 < r i
  small : ∀ i ∈ I, r i ≤ 1/16
  apart : ∀ i ∈ I, ∀ j ∈ I, i < j → 4 * r j * scale G n ≤ ‖G (i+(n-j)) 0‖

variable {u : ℕ → ℝ}

public lemma Fractions.smaller (p : Fractions n I G u) (e : J ⊆ I) : Fractions n J G u :=
  ⟨fun _ h ↦ p.earlier _ (e h),fun _ h ↦ p.pos _ (e h),fun _ h ↦ p.small _ (e h),
    fun _ h _ m ↦ p.apart _ (e h) _ (e m)⟩

namespace StringOfDisks

variable (h : StringOfDisks c n G)
include h

public lemma disjoint (p : Fractions n I G u) (l : i ∈ I) (m : j ∈ I) (b : i < j) :
    Disjoint (G i '' ball 0 (u i)) (G j '' ball 0 (u j)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,v,rfl⟩ ⟨y,w,e⟩
  have J := p.earlier j m
  have K : i+(n-j) < n := by omega
  rw [mem_ball_zero_iff] at v w
  have a : x ∈ disk := mem_ball_zero_iff.mpr (by linarith [p.small _ l])
  have d : y ∈ disk := mem_ball_zero_iff.mpr (by linarith [p.small _ m])
  have f : G (i+(n-j)) x = G n y := by
    rw [h.iterate a K.le,← e,← h.iterate d (show j+(n-j) ≤ n by omega),Nat.add_sub_of_le J.le]
  have g := size (h.hol _ K.le) (h.inj _ K.le) (show (1:ℝ)/16 ≤ 1/8 by norm_num)
    (show ‖x‖ ≤ 5*(1/16)/4 by linarith [p.small _ l])
  have o := size (h.hol _ le_rfl) (h.inj _ le_rfl) (show ‖y‖ ≤ 1/8 by linarith [p.small _ m])
    (show ‖y‖ ≤ 5*‖y‖/4 by linarith [norm_nonneg y])
  have D := h.separated (I:={i+(n-j)}) (by simpa using K)
  have k := D.bound (Finset.mem_singleton_self _)
  rw [f,norm_sub_rev] at g
  rw [h.final,sub_zero] at o
  change _ ≤ _ * scale G _ at g o
  linarith only [k,g,o,p.apart _ l _ m b,mul_lt_mul_of_pos_right w (h.positive le_rfl),
    norm_sub_norm_le (G (i+(n-j)) 0) (G n y)]

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
