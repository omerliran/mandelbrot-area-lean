module

public import MandelbrotArea.MarkedBarrier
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
# Transport of relative position inside a disk of continuation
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

open Preimages
namespace Route

open Marked

@[expose] public def reach : ℝ := (10^235)^4

public lemma reach_large : 10^15 ≤ reach := by norm_num [reach]

public lemma reach_pos : 0 < reach := by linarith only [reach_large]

public lemma width (v : 0 < D) : 10^15*D ≤ reach*D :=
  mul_le_mul_of_nonneg_right reach_large v.le

public lemma margin (v : 0 < D) : 10^14*D ≤ windowRadius (reach*D/2) := by
  unfold windowRadius Marked.innerRadius reach
  linarith only [v]

public lemma restrict (h : Pull a R n g) (b : ball x r ⊆ ball a R) : Pull x r n g :=
  ⟨h.ana.mono b,fun _ t ↦ h.ends _ (b t)⟩

public lemma based (p : 0 < D) (t : reach*D ≤ 2) (v : Pull x (reach*D) n g)
    (e : dist a x ≤ 10^12*D) (r : g a = a) : Based a (reach*D/2) n g := by
  refine ⟨by linarith only [width p,p],by linarith,restrict v ?_,r⟩
  intro u h
  rw [mem_ball] at h ⊢
  linarith only [dist_triangle u a x,h,e,width p,p]

public lemma from_contact (h : Based a R n g) (m : z ∈ ball a (windowRadius R)) :
    Close z (g z) n 2 := by
  intro i l
  change dist (g z) (post g i z) ≤ _
  have d : dist (post g i z) z = ‖(quad z)^[i] (g z)‖^2 := Marked.offset _ _ _
  linarith only [d,h.control m l,dist_triangle_right (g z) (post g i z) z,dist_comm z (g z),
    dist_nonneg (x:=z) (y:=g z)]

public lemma travel (p : 0 < D) (t : reach*D ≤ 2) (v : Pull x (reach*D) n g)
    (e : dist y x ≤ D) (m : z ∈ ball x (16*D)) (b : 1 ≤ B) (h : Close y (g y) n B) :
    Close z (g z) n (3*B^2+2) := by
  rw [mem_ball] at m
  by_cases s : ∃ a ∈ ball y (10^11*D), g a = a
  · obtain ⟨a,l,r⟩ := s
    have l' := mem_ball.mp l
    have w := based p t v (a:=a) (by linarith only [dist_triangle a y x,l',e,p]) r
    have u : z ∈ ball a (windowRadius (reach*D/2)) := mem_ball.mpr (by
      linarith only [margin p,dist_triangle_right z a x,dist_triangle a y x,l',m,e,p])
    intro i j
    exact (from_contact w u i j).trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg B])
      (sq_nonneg _))
  push Not at s
  have q : Pull y (10^11*D) n g := by
    apply restrict v
    intro u l
    rw [mem_ball] at l ⊢
    linarith only [l,e,dist_triangle u y x,width p,p]
  intro i j
  have o (u) (l : u ∈ ball y (10^11*D)) : id u ≠ post g i u :=
    (q.off_value (Nat.succ_pos _) j l).symm
  have d : Peers.Avoids (Graphs.relative g (post g i) id) y (10^11*D) :=
    Peers.avoids q.ana (Rigidity.marks q j).ana analyticOnNhd_id o
      (fun _ l ↦ q.apart (Nat.succ_pos _) j l) s
  have l (w : ℂ) : dist (id w) (post g i w) = ‖(quad w)^[i] (g w)‖^2 := by
    rw [id_eq,dist_comm]; exact Marked.offset _ _ _
  have w := Preimages.factor (by positivity) d o b (by rw [l]; exact h _ j)
    (x:=z) (by rw [mem_ball,safe]; linarith only [m,dist_triangle_right z y x,e,p])
  rw [l] at w
  exact w.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
