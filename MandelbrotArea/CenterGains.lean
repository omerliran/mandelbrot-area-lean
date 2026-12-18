module

public import MandelbrotArea.GuardedGap
public import MandelbrotArea.ClusterCoverage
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
# Changes in the nearest center distance at consecutive period cutoffs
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

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

/-- Use the period cutoff n+1 so that zero is always a candidate. -/
public lemma nearest_succ (c : ℂ) (n : ℕ) : ∃ H, Cluster.Nearest c (n+1) H := by
  obtain ⟨G,_,b⟩ := LocalSize.hit (show critical 0 0 = 0 from rfl)
  have j := Nat.le_of_dvd (Nat.succ_pos 0) b
  obtain ⟨H,m,l⟩ := (Cluster.cutoff (n+1)).exists_min_image (fun V ↦ dist c (central V).val)
    ⟨G,mem_cutoff.mpr (by omega)⟩
  exact ⟨H,mem_cutoff.mp m,fun _ e ↦ l _ (mem_cutoff.mpr e)⟩

@[expose] public def closest (c : ℂ) (n : ℕ) := (nearest_succ c n).choose
@[expose] public def proximity (c : ℂ) (n : ℕ) := dist c (central (closest c n)).val
@[expose] public def gain (c : ℂ) (n : ℕ) := proximity c (n-1) / proximity c n - 1

public lemma closest_spec (c : ℂ) (n : ℕ) : Cluster.Nearest c (n+1) (closest c n) :=
  (nearest_succ c n).choose_spec

public lemma proximity_pos (o : c ∉ attracting) (n : ℕ) : 0 < proximity c n :=
  center_dist_pos o _

public lemma proximity_mono (c : ℂ) (v : j ≤ n) : proximity c n ≤ proximity c j :=
  (closest_spec c n).2 _ ((closest_spec c j).1.trans (Nat.succ_le_succ v))

public lemma gain_nonneg (o : c ∉ attracting) (n : ℕ) : 0 ≤ gain c n := by
  rw [gain,sub_nonneg,one_le_div (proximity_pos o n)]
  exact proximity_mono c (Nat.sub_le _ _)

public lemma gap_clear (c : ℂ) (n : ℕ) : clear c (proximity c n) (n+1) := by
  intro a m i l e
  obtain ⟨G,rfl,b⟩ := LocalSize.hit e
  have u := (closest_spec c n).2 G ((Nat.le_of_dvd (Nat.succ_pos _) b).trans l)
  rw [mem_ball,dist_comm] at m
  exact m.not_ge u

public theorem gap_at_gain (o : c ∉ attracting) (p : 0 < gain c n) :
    period (closest c n) = n+1 ∧ Gap c (closest c n) (gain c n) := by
  have l : 0 < n := by
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t,gain,Nat.zero_sub,div_self (proximity_pos o 0).ne',sub_self] at p
    exact p.false
  have e : period (closest c n) = n+1 := by
    apply (closest_spec c n).1.eq_or_lt.resolve_right
    intro k
    rw [gain,sub_pos,lt_div_iff₀ (proximity_pos o n),one_mul] at p
    exact p.not_ge ((closest_spec c (n-1)).2 _ (by omega : period (closest c n) ≤ n-1+1))
  refine ⟨e,?_⟩
  rw [Gap,e,Nat.add_sub_cancel]
  refine ⟨gap_clear _ _,?_⟩
  change clear c ((1+gain c n)*proximity c n) n
  rw [gain,add_sub_cancel,div_mul_cancel₀ _ (proximity_pos o n).ne']
  have h := gap_clear c (n-1)
  rwa [Nat.sub_add_cancel l] at h

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
