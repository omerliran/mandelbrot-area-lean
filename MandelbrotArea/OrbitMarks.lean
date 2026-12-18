module

public import MandelbrotArea.MarkRatio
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
# Ratios of the marked points of a holomorphic preimage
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

namespace Marked
open Carve

@[expose] public def post (g : ℂ → ℂ) (i : ℕ) := Rigidity.point g (i+1)

/-- Only one branch is specified. Other roots may collide. -/
public structure Based (a : ℂ) (R : ℝ) (n : ℕ) (g : ℂ → ℂ) : Prop where
  pos : 0 < R
  width : R ≤ 1
  pull : Pull a R n g
  base : g a = a

namespace Based
variable (h : Based a R n g)
include h

public lemma hol (l : i < n) : AnalyticOnNhd ℂ (post g i) (ball a R) :=
  (Rigidity.marks h.pull l).ana

public lemma off (l : i < n) (z) (m : z ∈ ball a R) : post g i z ≠ z :=
  h.pull.off_value (Nat.succ_pos _) l m

public lemma sep (l : i < n) (z) (m : z ∈ ball a R) : post g i z ≠ g z :=
  (h.pull.apart (Nat.succ_pos _) l m).symm

public lemma diff (l : i < n) (u : j < n) (k : i ≠ j) (z) (m : z ∈ ball a R) :
    post g i z ≠ post g j z := by
  rcases k.lt_or_gt with q|q
  · exact h.pull.apart (Nat.succ_lt_succ q) u m
  exact (h.pull.apart (Nat.succ_lt_succ q) l m).symm

public lemma param_size (m : z ∈ ball a R) : ‖z‖ ≤ 3 := by
  have q : critical n a = 0 := by
    simpa only [critical_eq,h.base] using h.pull.ends a (mem_ball_self h.pos)
  have l : ‖a‖ ≤ 2 := (Transverse.Post.of_center q (by
    intro i d
    rw [← Rigidity.meet h.base]
    exact h.pull.simple_root d (mem_ball_self h.pos))).bounded 0 (Nat.zero_le _)
  have p := mem_ball.mp m
  rw [dist_eq_norm] at p
  linarith only [p,l,h.width,norm_sub_norm_le z a]

public lemma compare (l : i < n) (u : j < n) (k : i ≠ j) :
    Peers.Avoids (Graphs.relative (post g i) g (post g j)) a R :=
  Peers.avoids (h.hol l) h.pull.ana (h.hol u) (h.sep u) (h.sep l) (h.diff l u k)

public lemma compare_small (l : i < n) (u : j < n) (k : i ≠ j) :
    Peers.Avoids (Graphs.relative (post g i) (post g j) g) a R :=
  Peers.avoids (h.hol l) (h.hol u) h.pull.ana (fun z m ↦ (h.sep u z m).symm)
    (h.diff l u k) (h.sep l)

public lemma parameter (l : i < n) (u : j < n) (k : i ≠ j) :
    Peers.Avoids (Graphs.relative id (post g i) (post g j)) a R :=
  Peers.avoids analyticOnNhd_id (h.hol l) (h.hol u) (h.diff u l k.symm)
    (fun z m ↦ (h.off l z m).symm) (fun z m ↦ (h.off u z m).symm)

end Based

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
