module

public import MandelbrotArea.PrefixMotion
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
# A group of close visits and a gap to the rest of the orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

/-- The parameter scale of the cluster is the square of the spatial scale. -/
public structure Grouped (c x : ℂ) (j n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  index : j < n
  ends : (quad c)^[n] x = 0
  scale : dist ((quad c)^[j+1] x) x = r^2
  before : ∀ i < j, 10^154*r^2 ≤ dist ((quad c)^[i+1] x) x
  split : ∀ i < n, 10^24 * dist ((quad c)^[i+1] x) ((quad c)^[j+1] x) ≤ r^2 ∨
    10^154*r^2 ≤ dist ((quad c)^[i+1] x) x

public lemma offset (c x : ℂ) (i : ℕ) :
    dist ((quad c)^[i+1] x) c = ‖(quad c)^[i] x‖^2 := by
  rw [iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow]

namespace Grouped
variable (h : Grouped c x j n r)
include h

public lemma initial (u : ‖(quad c)^[j] x‖^2 ≤ 3*r^2) : Prefix c x j r := by
  have t : dist x c ≤ 4*r^2 := by
    rw [← offset] at u
    linarith only [u,h.scale,dist_triangle_left x c ((quad c)^[j+1] x)]
  refine ⟨h.pos,t,fun i b ↦ ?_,?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← offset]
    linarith only [h.before i b,t,sq_nonneg r,dist_triangle_right ((quad c)^[i+1] x) x c]
  exact le_of_sq_le_sq (by linarith only [u,sq_nonneg r]) (by linarith only [h.pos])

variable (u : ‖(quad c)^[j] x‖^2 ≤ 3*r^2) (k : r * ‖mulAt c x j‖ ≤ 10^6)
include u k

omit u in
public lemma close :
    dist ((quad c)^[j+1] x) x * ‖mulAt c x j‖ ≤ 10^8*r := by
  rw [h.scale]
  linarith only [h.pos,mul_le_mul_of_nonneg_left k h.pos.le]

public lemma length : j+(j+1) ≤ n := by
  have := h.index
  by_contra! b
  have t := (h.initial u).prior (i:=n-(j+1)) (by omega) (h.close k)
  rw [← iterate_add_apply,Nat.sub_add_cancel h.index,h.ends,norm_zero] at t
  linarith only [t,h.pos]

public lemma next :
    10^24 * ‖(quad c)^[j] ((quad c)^[j+1] x)‖^2 ≤ r^2 + 10^24 * ‖(quad c)^[j] x‖^2 := by
  have d := h.initial u
  have e := (d.distortion le_rfl (h.close k)).1
  rw [h.scale,← iterate_add_apply] at e
  have a : ‖(quad c)^[j+(j+1)] x‖ ≤ 10^7*r := by
    rw [dist_eq_norm] at e
    linarith only [d.finish,e,mul_le_mul_of_nonneg_left k h.pos.le,h.pos,
      norm_sub_norm_le ((quad c)^[j+(j+1)] x) ((quad c)^[j] x)]
  rw [← iterate_add_apply]
  rcases (h.length u k).eq_or_lt with l|l
  · rw [l,h.ends,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  rcases h.split _ l with b|b
  · rw [← offset,← offset]
    linarith only [b,dist_triangle ((quad c)^[j+(j+1)+1] x) ((quad c)^[j+1] x) c]
  have y := dist_triangle ((quad c)^[j+(j+1)+1] x) c x
  rw [offset,dist_comm c] at y
  linarith only [b,y,d.start,pow_le_pow_left₀ (norm_nonneg _) a 2,sq_pos_of_pos h.pos]

public theorem slow : r * ‖mulAt c x j‖ ≤ 16 := by
  have t := (h.initial u).lower (h.close k)
  have e : ‖(quad c)^[j] ((quad c)^[j+1] x)‖ ≤ 2*r :=
    le_of_sq_le_sq (by linarith only [h.next u k,u,sq_nonneg r]) (by linarith only [h.pos])
  rw [h.scale,dist_eq_norm] at t
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [t,e,(h.initial u).finish,
    norm_sub_le ((quad c)^[j] ((quad c)^[j+1] x)) ((quad c)^[j] x)]

end Grouped

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
