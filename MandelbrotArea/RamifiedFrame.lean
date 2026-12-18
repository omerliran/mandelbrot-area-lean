module

public import MandelbrotArea.RamifiedSuffix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Critical values forced by rapid expansion on the final segment
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public structure Link (x z w : ℂ) (q b : ℕ) (A B : ℝ) : Prop where
  nz : 0 < ‖w‖
  endpt : (quad x)^[q+1] w = 0
  prior : (quad x)^[b] z = w
  initial : ‖z‖ ≤ B*‖w‖
  slope : ‖mulAt x w (q+1)‖ * ‖mulAt x z b‖ ≤ A

public lemma link (h : Pull c R (q+1+b) f) (m : x ∈ ball c R)
    (l : comparable x (f x) (q+1+b) B) (e : ‖mulAt x (f x) (q+1+b)‖ ≤ A) :
    Link x (f x) ((quad x)^[b] (f x)) q b A B := by
  have u : b < q+1+b := by omega
  refine ⟨norm_pos_iff.mpr (h.simple_root u m),?_,rfl,l b u,?_⟩
  · rw [← iterate_add_apply,h.ends x m]
  rwa [NeutralCycle.weight_add,norm_mul] at e

public lemma Link.charge (d : Link x z w q b A B)
    (m : ∀ i < b, ‖w‖ ≤ dist (critical i x) w) :
    ‖mulAt x w (q+1)‖ ≤ 2*A*B := by
  have t := (avoid_post d.nz d.prior m).trans
    (mul_le_mul_of_nonneg_left d.initial (by positivity))
  have p := d.nz
  have j : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans d.initial) p
  apply le_of_mul_le_mul_right _ p
  linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg (mulAt x w (q+1))),
    mul_le_mul_of_nonneg_right d.slope (mul_nonneg j p.le)]

public lemma Link.at_center (d : Link x z w q b A B) (e : critical q x = 0)
    (u : ∀ i < q, 2*‖w‖ ≤ ‖critical i x‖) :
    ‖mulAt x w (q+1)‖ ≤ 2*A*B := by
  have t := peer_bound e u d.nz d.prior d.initial
  have j : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans d.initial) d.nz
  linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg (mulAt x w (q+1))),
    mul_le_mul_of_nonneg_right d.slope j]

/-- A fast suffix forces at least one new critical value to enter a small disk. -/
public structure Fast (x z w : ℂ) (q b : ℕ) (K : ℝ) : Prop where
  nz : 0 < ‖w‖
  endpt : (quad x)^[q+1] w = 0
  prior : (quad x)^[b] z = w
  fast : 128 < ‖mulAt x w (q+1)‖
  high : ∀ i < q, (256*K+2)*‖w‖ ≤ ‖critical i x‖
  hit : ∃ i < b, dist (critical i x) w < ‖w‖

public lemma Fast.peer (s : Fast x z w q b K) (k : 1 ≤ K) : critical q x ≠ 0 := by
  intro d
  obtain ⟨i,_,e⟩ := s.hit
  obtain ⟨j,l,g⟩ := repeats d i
  rw [g] at e
  rcases l.eq_or_lt with rfl|v
  · rw [d,dist_zero_left] at e
    exact lt_irrefl _ e
  have y := dist_triangle (critical j x) w 0
  rw [dist_zero_right,dist_zero_right] at y
  linarith only [y,e,s.high j v,mul_le_mul_of_nonneg_right k s.nz.le,s.nz]

public theorem Fast.later (s : Fast x z w q b K) (k : 1 ≤ K)
    (o : ∀ y, (quad x)^[q] y = 0 → y ≠ quad x w →
      dist x (quad x w) ≤ K * dist x y) :
    ∃ i < b, q < i ∧ dist (critical i x) w < ‖w‖ := by
  have u := activated s.nz k s.high s.endpt s.fast o
  obtain ⟨i,l,e⟩ := s.hit
  have y := dist_triangle (critical i x) w 0
  rw [dist_zero_right,dist_zero_right] at y
  refine ⟨i,l,?_,e⟩
  rcases lt_trichotomy i q with a|rfl|a
  · linarith only [y,e,s.high i a,mul_le_mul_of_nonneg_right k s.nz.le,s.nz]
  · linarith only [y,u,e]
  exact a

end
end MandelbrotArea.Periods.Ramified
