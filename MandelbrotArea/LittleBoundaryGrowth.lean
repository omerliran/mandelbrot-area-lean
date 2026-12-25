module

public import MandelbrotArea.LittleBoundaryLift
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Control of pseudohyperbolic displacement by a compact annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

public lemma room_square : room (z^2) ≤ 2*room z := by
  rw [room,room,norm_pow]
  nlinarith only [sq_nonneg (1-‖z‖^2)]

public lemma down (h : z ∈ ann) (v : w ∈ ann) (b : 0 ≤ B)
    (e : ‖(2:ℂ)*x‖^2 ≤ B * (room (z^2) * room (w^2))) :
    ‖x‖^2 ≤ B * (room z * room w) := by
  have q := mul_le_mul (room_square (z:=z)) (room_square (z:=w))
    (positive (ann_square v).2).le (by have := positive h.2; positivity)
  rw [norm_mul,Complex.norm_ofNat] at e
  linarith only [e.trans (mul_le_mul_of_nonneg_left q b)]

public lemma descend (p : 0 < r) (s : MapsTo f ann ann)
    (u : ∀ z ∈ band r, f (z^2) = (f z)^2)
    (v : ∀ z ∈ band r, g (z^2) = 2*g z)
    (b : 0 ≤ B) (base : ∀ z : ℂ, r^2 ≤ ‖z‖ → ‖z‖ ≤ r →
      ‖g z‖^2 ≤ B * (room z * room (f z)))
    (i : z ∈ ann) (a : r^2 ≤ ‖z‖) (k : ‖z‖^(2^n:ℕ) ≤ r) :
    ‖g z‖^2 ≤ B * (room z * room (f z)) := by
  induction n generalizing z with
  | zero => exact base z a (by simpa using k)
  | succ n ih =>
    rcases le_or_gt ‖z‖ r with m|m
    · exact base z a m
    have t : z ∈ band r := ⟨m,i.2⟩
    have e : r^2 ≤ ‖z^2‖ := by rw [norm_pow]; gcongr
    have j : ‖z^2‖^(2^n:ℕ) ≤ r := by
      rw [norm_pow,← pow_mul]
      rw [pow_succ'] at k
      exact k
    have d := ih (ann_square i) e j
    rw [u _ t,v _ t] at d
    exact down i (s i) b d

public lemma log_bound (p : 0 < r) (l : r < 1)
    (s : MapsTo f ann ann) (a : ContinuousOn f ann) (d : ContinuousOn g ann)
    (u : ∀ z ∈ band r, f (z^2) = (f z)^2)
    (v : ∀ z ∈ band r, g (z^2) = 2*g z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ band r, ‖g z‖^2 ≤ B * (room z * room (f z)) := by
  let S := {z : ℂ | r^2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}
  have sub : S ⊆ ann := fun _ h ↦ ⟨lt_of_lt_of_le (by positivity) h.1,h.2.trans_lt l⟩
  have k : IsCompact S := by
    refine (isCompact_closedBall (0:ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact fun _ h ↦ mem_closedBall_zero_iff.mpr h.2
  have c : Continuous room := continuous_const.sub (continuous_norm.pow 2)
  have t : ContinuousOn (fun z ↦ ‖g z‖^2 / (room z * room (f z))) S :=
    ((d.mono sub).norm.pow 2).div
      (c.continuousOn.mul (c.comp_continuousOn (a.mono sub))) fun _ h ↦
        (mul_pos (positive (sub h).2) (positive (s (sub h)).2)).ne'
  obtain ⟨B,h⟩ := k.bddAbove_image t
  refine ⟨max 0 B,le_max_left _ _,fun z w ↦ ?_⟩
  obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one p w.2
  have j := band_sub p w
  apply descend p s u v (le_max_left 0 B) _ j
    ((pow_le_of_le_one p.le l.le (by decide : (2:ℕ) ≠ 0)).trans w.1.le)
    ((pow_le_pow_of_le_one j.1.le w.2.le Nat.lt_two_pow_self.le).trans e.le)
  intro x b q
  have m : x ∈ S := ⟨b,q⟩
  exact (div_le_iff₀ (mul_pos (positive (sub m).2) (positive (s (sub m)).2))).mp
    ((h ⟨x,m,rfl⟩).trans (le_max_right _ _))

public lemma difference (k : z ∈ ann) (l : w ∈ ann) (e : exp x * w = z) :
    ‖z-w‖ ≤ 2*‖x‖ := by
  rcases le_total ‖x‖ 1 with t|t
  · rw [← e,show exp x * w - w = (exp x - 1)*w by ring,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) l.2.le).trans (Complex.norm_exp_sub_one_le t)
  exact (norm_sub_le _ _).trans (by linarith [k.2,l.2])

public lemma hyperbolic (k : z ∈ ann) (l : w ∈ ann) (b : 0 ≤ B)
    (a : ‖z-w‖^2 ≤ B*(room z*room w)) : ‖mobius z w‖ ≤ √(B/(B+1)) := by
  have e := defect k.2 l.2
  rw [← e,← mul_assoc] at a
  have d : ‖mobius z w‖^2 ≤ B * Surgery.Flow.gap z w := by
    rw [mobius_def,norm_div,div_pow]
    exact (div_le_iff₀ (pow_pos (norm_mobius_denom_pos k.2 l.2) 2)).mpr a
  rw [Surgery.Flow.gap,room] at d
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  linarith

public theorem controlled (p : 0 < r) (l : r < 1)
    (s : MapsTo f ann ann) (a : ContinuousOn f ann)
    (v : DiskIndex.Logged g (ball 0 1)) (q : ∀ z ∈ ann, g z = z / f z)
    (d : ∀ z ∈ band r, f (z^2) = (f z)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧ ∀ z ∈ band r, ‖mobius z (f z)‖ ≤ C := by
  obtain ⟨L,u,m,w⟩ := log_lift p l s v q d
  obtain ⟨B,b,h⟩ := log_bound p l s a u d w
  refine ⟨√((4*B)/(4*B+1)),Real.sqrt_nonneg _,?_,?_⟩
  · have j : 4*B/(4*B+1) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) j
  intro z i
  have t := band_sub p i
  apply hyperbolic t (s t) (by positivity)
  have e := pow_le_pow_left₀ (norm_nonneg _) (difference t (s t) (m z t)) 2
  linarith only [e,h z i]

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
