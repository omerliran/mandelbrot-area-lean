module

public import MandelbrotArea.CuspTrap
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
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounding the multiplier at the actual period of a trapped point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Visits.Punctures.Preimages Univalent.Punctured
namespace Clearance

open Visits
namespace Trap

variable (h : Trap c i R ρ f g)
include h

public lemma terminal (m : w ∈ disk) :
    (1-‖w‖) * ‖mulAt c (g w) (i+1)‖ * ‖deriv g w‖ ≤ 4*(1024*R)^2 := by
  have a := h.chart
  have b := mem_ball_zero_iff.mp (a.bound m)
  have t := Univalent.Cut.slope_bound a.target a.bound (mem_ball_zero_iff.mp m)
  rw [mulAt_step,norm_mul,norm_mul,Complex.norm_ofNat,
    show point c (g w) i = f w from a.solves w m,mul_assoc, mul_assoc,a.slope m]
  linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg (f w)),
    mul_le_mul_of_nonneg_right b.le ((norm_nonneg (f w)).trans b.le)]

public lemma prior_at (m : w ∈ disk) (l : j ≤ i) (s : ClearValue c i (g 0) ρ)
    (t : dist ((quad c)^[j] (g w)) c ≤ ρ/2) :
    (1-‖w‖)*ρ ≤ 4*‖mulAt c (g w) j‖*‖deriv g w‖ := by
  have a := h.chart
  have r := a.string
  have b : ρ ≤ dist (images c g j 0) c := s j l
  have d : ρ ≤ 2 * dist (images c g j 0) (images c g j w) := by
    change dist (images c g j w) c ≤ _ at t
    linarith only [t,b,dist_triangle (images c g j 0) (images c g j w) c]
  have y := (Univalent.reverse_growth (r.hol _ l) (r.inj _ l) (mem_ball_zero_iff.mp m)).1
  rw [← dist_eq_norm,images,deriv_comp _ (state c (g w) j).2.differentiableAt
    (a.source.ana w m).differentiableAt,(state _ _ _).2.deriv,norm_mul] at y
  rw [images] at d
  unfold mulAt
  linarith only [y,mul_le_mul_of_nonneg_left d (sub_pos.mpr (mem_ball_zero_iff.mp m)).le]

public lemma prior (m : w ∈ disk) (l : j ≤ i) (s : Hole c n ρ) (v : i < n)
    (t : dist ((quad c)^[j] (g w)) c ≤ ρ/2) :
    (1-‖w‖)*ρ ≤ 4*‖mulAt c (g w) j‖*‖deriv g w‖ :=
  h.prior_at m l (s.values v ((h.chart.solves _ Charts.center_mem).trans h.chart.base)) t

public theorem periodic_at (s : ClearValue c i (g 0) ρ) (rad : 0 < ρ)
    (inward : (1024 * R)^2 < ρ/10^103) (bound : 10^120 * R^2 ≤ ε * ρ)
    (m : z ∈ closedBall c ((1024*R)^2)) (p : 0 < k) (b : k ≤ i+1)
    (e : (quad c)^[k] z = z) : ‖mulAt c z k‖ ≤ ε := by
  have a := closedBall_subset_ball inward m
  have y := mem_closedBall.mp (h.into a)
  obtain ⟨w,t,rfl,d⟩ := h.covers _ a
  let j := i+1-k
  have q : k+j = i+1 := Nat.add_sub_of_le b
  have v := NeutralCycle.weight_add c (g w) k j
  rw [q,NeutralCycle.weight_turn (c:=c) (p:=g w) p e] at v
  have x := h.terminal t
  rw [v,norm_mul] at x
  have z : dist ((quad c)^[j] (g w)) c ≤ ρ/2 := by
    rw [← q,Nat.add_comm,iterate_add_apply,e] at y
    linarith only [y,inward,rad]
  have u := h.prior_at t (show j ≤ i by omega) s z
  have r := mul_le_mul_of_nonneg_left u (mul_nonneg (sub_pos.mpr (mem_ball_zero_iff.mp t)).le
    (norm_nonneg (mulAt c (g w) k)))
  have o := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) d 2)
    (mul_nonneg (norm_nonneg (mulAt c (g w) k)) rad.le)
  apply le_of_mul_le_mul_right _ rad
  linarith only [o,r,x,bound,sq_nonneg R]

public theorem periodic (s : Scale c n R ρ ε) (l : i < n)
    (m : z ∈ closedBall c ((1024*R)^2)) (p : 0 < k) (b : k ≤ i+1)
    (e : (quad c)^[k] z = z) : ‖mulAt c z k‖ ≤ ε :=
  h.periodic_at (s.hole.values l ((h.chart.solves _ Charts.center_mem).trans h.chart.base))
    s.rad s.inward s.bound m p b e

end Trap

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
