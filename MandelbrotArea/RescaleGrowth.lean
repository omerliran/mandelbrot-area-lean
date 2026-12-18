module

public import MandelbrotArea.RescalePacking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Linear growth for all scaled logarithmic derivatives on separated disks
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

@[expose] public def bound : ℝ := 401*rate

public lemma bound_one : 1 ≤ bound := by
  unfold bound
  linarith only [rate_large]

namespace Spacing
variable (s : Spacing c n w R d)
include s

public lemma restrict (b : 1 ≤ r) (a : r ≤ R) : Spacing c n w r d := by
  have u : ball w (4*(r*d)) ⊆ ball w (4*(R*d)) :=
    ball_subset_ball (by linarith only [mul_le_mul_of_nonneg_right a s.pos.le])
  exact ⟨s.root,b,s.pos,fun i p z h ↦ s.free i p z (u h),
    fun x h e y k ↦ s.split x (u h) e y (u k)⟩

public theorem growth (l : i < n) (m : x ∈ ball w (R*d)) :
    d*speed c i x ≤ bound*R := by
  classical
  let S := {z ∈ ball w (4*(R*d)) | (quad c)^[n] z = 0}
  have f : S.Finite := (zeros_finite c n).subset (fun _ v ↦ ⟨_,le_rfl,v.2⟩)
  let I := f.toFinset
  have a : (I.card:ℝ) ≤ 400*R^2 := pack s.pos s.large (w:=w)
    (fun _ v ↦ (f.mem_toFinset.mp v).1) (fun x h y k ↦
      s.split _ (f.mem_toFinset.mp h).1 (f.mem_toFinset.mp h).2 _
        (f.mem_toFinset.mp k).1 (f.mem_toFinset.mp k).2)
  have p := zero_lt_one.trans_le s.large
  have b := s.pos
  have y := zero_rate s.root (by positivity : 0 < R*d) l (s.free i l)
    (p:=I.card) ⟨I,le_rfl,fun z h g ↦ f.mem_toFinset.mpr ⟨h,g⟩⟩ m
  have v := zero_le_one.trans rate_large
  unfold bound
  apply le_of_mul_le_mul_left _ p
  linarith only [y,mul_le_mul_of_nonneg_left a v,
    mul_le_mul_of_nonneg_left (one_le_pow₀ s.large (n:=2)) v]

public lemma local_bound (l : i < n) : d*speed c i w ≤ bound := by
  simpa only [mul_one] using (s.restrict le_rfl s.large).growth l
    (mem_ball_self (by simpa using s.pos : 0 < 1*d))

end Spacing

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
