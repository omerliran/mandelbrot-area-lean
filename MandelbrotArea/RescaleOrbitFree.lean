module

public import MandelbrotArea.RescaleAccurate
public import MandelbrotArea.RescaleEarlier
public import MandelbrotArea.RimPrefixes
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform separation from the critical value along the path
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

/-- At a point of the tube, a near hit at an earlier time would
give a puncture closer than the thickness of the tube. -/
public lemma earlier_lower (e : 0 < η) (a : η ≤ K) (l : 0 < d)
    (wz : z ∈ Tube c {y | Earlier c n y} K η d) (p : 0 < r)
    (h : ∀ j < n, 32*r ≤ ‖critical j c‖) (t : i < n) :
    η/K*r ≤ ‖(quad c)^[i] z‖ := by
  have j := e.trans_le a
  rcases le_or_gt r ‖(quad c)^[i] z‖ with v|v
  · exact (mul_le_of_le_one_left p.le ((div_le_one j).mpr a)).trans v
  obtain ⟨y,m,b⟩ := accurate_zero p rfl v (fun _ u ↦ h _ (u.trans_lt t))
  rw [div_mul_eq_mul_div,div_le_iff₀ j]
  apply le_of_mul_le_mul_right _ l
  have w := wz.2 y ⟨_,t,m⟩
  rw [dist_comm] at w
  linarith only [mul_le_mul_of_nonneg_left w p.le,b,
    mul_le_mul_of_nonneg_left wz.1 (norm_nonneg ((quad c)^[i] z))]

@[expose] public def cut (K η ι : ℝ) := (η/K)^2*(ι/(128*32^2))

public lemma cut_pos (e : 0 < η) (a : η ≤ K) (l : 0 < ι) :
    0 < cut K η ι := by
  have := e.trans_le a
  unfold cut
  positivity

public lemma cut_le (e : 0 < η) (a : η ≤ K) (l : 0 < ι) :
    cut K η ι ≤ ι := by
  unfold cut
  have u : (η/K)^2 ≤ 1 := pow_le_one₀ (div_nonneg e.le (e.trans_le a).le) ((div_le_one (e.trans_le a)).mpr a)
  exact (mul_le_of_le_one_left (by positivity) u).trans (by linarith only [l])

public lemma tube_orbit (s : NoShort c (n+1)) (e : 0 < η) (a : η ≤ K) (l : 0 < d)
    (o : 0 < ι) (b : ClearDisk c n (ι*d)) (u : z ∈ Tube c {y | Earlier c n y} K η d)
    (t : 0 < i) (m : i ≤ n) : cut K η ι * d ≤ dist ((quad c)^[i] z) c := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  let r := Real.sqrt (ι*d/(128*32^2))
  have p : 0 < r := by unfold r;positivity
  have j : r^2 = ι*d/(128*32^2) := Real.sq_sqrt (by positivity)
  have f (k) (w : k < n) : 32*r ≤ ‖critical k c‖ := by
    have q := radius_floor b.pos (s (k+1) (by omega)) (b.injective w.le) (b.avoids k w.le)
    by_contra! v
    linarith only [q,j,pow_lt_pow_left₀ v (norm_nonneg _) (by decide : 2 ≠ 0)]
  rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have y := e.trans_le a
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (earlier_lower e a l u p f m) 2)
  rw [mul_pow,j,cut]
  exact le_of_eq (by ring)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
