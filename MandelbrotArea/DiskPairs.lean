module

public import MandelbrotArea.OrbitLimits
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nearby values of a squaring chart

In the pseudohyperbolic distance on the unit disk, the distance
between two squares factors into the distances to the two roots.
A single small target disk therefore gives two small source disks
with bounds independent of the position of the branch value.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public lemma mobius_pair (u z : ℂ) :
    ‖mobius (u^2) (z^2)‖ = ‖mobius u z‖ * ‖mobius (-u) z‖ := by
  rw [← norm_mul,mobius_def,mobius_def,mobius_def,div_mul_div_comm,map_neg,map_pow,
    show (u-z)*(-u-z) = -(u^2-z^2) by ring,
    show (1-conj u*z)*(1- -conj u*z) = 1-(conj u)^2*z^2 by ring,neg_div,norm_neg]

public lemma mobius_move (h : a ∈ disk) (p : x ∈ disk) (q : z ∈ disk) :
    ‖mobius (mobius a x) (mobius a z)‖ ≤ ‖mobius x z‖ := by
  have H := mem_ball_zero_iff.mp h
  have l := mapsTo_mobius H
  rw [mobius_def (mobius a x),norm_div,div_le_iff₀
    (norm_mobius_denom_pos (mem_ball_zero_iff.mp (l p)) (mem_ball_zero_iff.mp (l q))),
    mul_comm]
  exact (contDiffOn_mobius H).dist_le_mul_mobius_of_mapsTo_unit_ball
    (l.mono_right ball_subset_closedBall) (mem_ball_zero_iff.mp p) (mem_ball_zero_iff.mp q)

public lemma tiny (a : ‖x‖ < 1/4096) (b : ‖z‖ < 1/4096) :
    ‖mobius x z‖ < 1/256 := by
  rw [mobius_def,norm_div,div_lt_iff₀ (norm_mobius_denom_pos (by linarith) (by linarith))]
  have h := norm_sub_norm_le (1:ℂ) (conj x * z)
  rw [norm_one,norm_mul,RCLike.norm_conj] at h
  nlinarith [norm_sub_le x z,norm_nonneg x,norm_nonneg z]

public lemma two_roots (h : ‖mobius (u^2) (z^2)‖ < 1/256) :
    ‖mobius u z‖ < 1/16 ∨ ‖mobius (-u) z‖ < 1/16 := by
  rw [mobius_pair] at h
  by_contra! t
  nlinarith [t.1,t.2]

public lemma turn (k : AnalyticOnNhd ℂ g disk) (v : InjOn g disk) (a : u ∈ disk) :
    AnalyticOnNhd ℂ (g ∘ mobius u) disk ∧ InjOn (g ∘ mobius u) disk := by
  have h := mem_ball_zero_iff.mp a
  exact ⟨fun z t ↦ (k _ (mapsTo_mobius h t)).comp
    (contDiffAt_mobius (n:=⊤) h (mem_ball_zero_iff.mp t)).analyticAt,
    v.comp (injOn_mobius h) (mapsTo_mobius h)⟩

public lemma ninth (k : AnalyticOnNhd ℂ g disk) (v : InjOn g disk)
    (a : u ∈ disk) (p : z ∈ disk) (j : ‖mobius u z‖ ≤ 1/16) :
    9*dist (g z) (g u) ≤ ‖deriv (g ∘ mobius u) 0‖ := by
  obtain ⟨s,l⟩ := turn k v a
  have t := Univalent.growth s l (by linarith : ‖mobius u z‖ < 1)
  rw [comp_apply,mobius_mobius (mem_ball_zero_iff.mp a) (mem_ball_zero_iff.mp p),
    comp_apply,mobius_zero,← dist_eq_norm,
    le_div_iff₀ (by nlinarith : 0 < (1-‖mobius u z‖)^2)] at t
  have h : 9/16 ≤ (1-‖mobius u z‖)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left j (norm_nonneg (deriv (g ∘ mobius u) 0)),
    mul_le_mul_of_nonneg_left h (dist_nonneg (x:=g z) (y:=g u))]

public lemma relative (k : AnalyticOnNhd ℂ g disk) (v : InjOn g disk) (a : u ∈ disk)
    (p : z ∈ disk) (j : ‖mobius u z‖ ≤ 1/16) (e : b ∉ g '' disk) :
    2*dist (g z) (g u) ≤ dist (g u) b := by
  obtain ⟨s,l⟩ := turn k v a
  have r : b ∉ (g ∘ mobius u) '' disk := by
    rwa [image_comp,show mobius u '' disk = disk from image_mobius (mem_ball_zero_iff.mp a)]
  have h := not_lt.mp (fun t ↦ r (koebe_quarter s l (mem_ball.mpr t)))
  rw [comp_apply,mobius_zero,dist_comm] at h
  linarith [ninth k v a p j,dist_nonneg (x:=g z) (y:=g u)]

end
end MandelbrotArea.Periods.Renorm.Recurrence
