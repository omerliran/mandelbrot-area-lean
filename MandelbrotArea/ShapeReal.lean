module

public import MandelbrotArea.ShapeExcess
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Real centers with a uniformly expanding itinerary at every period at least three
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

namespace RealBranch

@[expose] public def orbit (i : ℕ) (t : ℝ) := (critical i (t:ℂ)).re

public lemma real (i : ℕ) (t : ℝ) : (orbit i t : ℂ) = critical i t := by
  have r : (critical i (t:ℂ)).im = 0 := by
    induction i with
    | zero => simp [critical]
    | succ i ih => simp [critical,pow_two,ih]
  exact Complex.ext rfl (by simpa using r.symm)

public lemma continuous (i : ℕ) : Continuous (orbit i) :=
  Complex.continuous_re.comp ((critical_entire _).continuous.comp Complex.continuous_ofReal)

public lemma succ (i : ℕ) (t : ℝ) : orbit (i+1) t = orbit i t ^ 2 + t := by
  apply Complex.ofReal_injective
  rw [real,Complex.ofReal_add,Complex.ofReal_pow,real,critical]

public lemma tip (i : ℕ) : orbit (i+1) (-2) = 2 := by
  induction i with
  | zero => norm_num [orbit,critical]
  | succ i ih => rw [succ (i+1),ih]; norm_num

public theorem positive_branch (n : ℕ) :
    ∃ a ∈ Ico (-2:ℝ) (-5/3), orbit (n+2) a = 0 ∧
      ∀ i ∈ Icc 1 (n+2), 0 ≤ orbit i a := by
  let S := {t : ℝ | ∀ i ∈ Icc 1 (n+2), 0 ≤ orbit i t}
  have c : IsClosed S := by
    simp only [S,ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous _)
  have b : (-2:ℝ) ∈ S := by
    rintro (_|i) u
    · exact (Nat.not_succ_le_zero 0 u.1).elim
    rw [tip]
    norm_num
  obtain ⟨a,⟨⟨l,r⟩,q⟩,j⟩ := (isCompact_Icc.inter_right c).exists_isGreatest
    (show (Icc (-2:ℝ) (-5/3) ∩ S).Nonempty from ⟨-2,⟨le_rfl,by norm_num⟩,b⟩)
  have g : a < -5/3 := r.lt_of_ne fun e ↦ by
    have h := q 2 ⟨by decide,by omega⟩
    rw [e] at h
    norm_num [orbit,critical] at h
  refine ⟨a,⟨l,g⟩,?_,q⟩
  by_contra w
  have e : ∀ᶠ t in 𝓝 a, ∀ i ∈ Icc 1 (n+2), 0 ≤ orbit i t := by
    rw [eventually_all_finite (finite_Icc _ _)]
    intro i v
    have z : 0 < orbit i a := (q i v).lt_of_ne fun h ↦ by
      have u : i < n+2 := v.2.lt_of_ne fun f ↦ w (f ▸ h.symm)
      have d := q (i+1) ⟨Nat.succ_pos _,u⟩
      rw [succ,← h] at d
      linarith
    exact (continuous i).continuousAt.eventually (le_mem_nhds z)
  obtain ⟨t,u,v,h⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
    ((gt_mem_nhds g : ∀ᶠ t in 𝓝 a, t < -5/3).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (s:=Ioi a)))).exists
  exact (show a < t from h).not_ge (j ⟨⟨l.trans (le_of_lt h),v.le⟩,u⟩)

end RealBranch

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
