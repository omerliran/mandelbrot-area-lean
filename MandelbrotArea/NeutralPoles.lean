module

public import MandelbrotArea.PoleDisk
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A neutral cycle has no invariant differential of the specified form

Pull back a disk in the escaping annulus for m³ successive times.
Invariance would require cost proportional to m³. The three distance
ranges together cost at most a constant times m².
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {q : ℕ} {c p w : ℂ}

namespace Orbit
variable (h : Orbit c p q)
include h

public theorem pays {b : ℕ → ℂ} {Q : ℂ → ℂ}
    (uQ : Controlled q (point c p) b Q) {δ m : ℝ} (a : 0 < δ) (t : δ ≤ 1) (v : 1 ≤ m) :
    Pays c Q
      (fun X ↦ 16*constant q b δ * cost q (point c p) m X)
      {z | ∀ i < q, δ/m^3 ≤ dist z (point c p i)} := by
  intro g an inj sm es sub
  let r := ‖deriv g 0‖/4
  have l : 0 ≤ r := by unfold r; positivity
  have k : ball (g 0) r ⊆ g '' ball 0 1 := by simpa [r] using koebe_quarter' an inj
  have n (i : ℕ) (u : i < q) : point c p i ∉ ball (g 0) r := by
    intro y
    obtain ⟨x,hx,e⟩ := k y
    exact avoids h.inside h.pos h.periodic i (e ▸ es x hx)
  have z : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have e := local_cost uQ a t v n (sub (mem_image_of_mem g z))
  have bnd : g '' ball 0 1 ⊆ closedBall 0 4 := by
    rintro _ ⟨y,d,rfl⟩
    exact mem_closedBall_zero_iff.mpr (sm _ d)
  have y := e.trans (mul_le_mul_of_nonneg_left ((charge _ _ _).mono k bnd) (constant_nn _ _ _))
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal l,ENNReal.coe_toReal,NNReal.coe_real_pi] at y
  unfold r at y
  linarith

public theorem annulus_zero {b : ℕ → ℂ} {Q : ℂ → ℂ}
    (uQ : Controlled q (point c p) b Q)
    (inv : ∀ x, Esc c x →
      Q x + Q (-x) =
        (2*x)^2 * Q (quad c x))
    (lo : 3 < ‖w‖) (hi : ‖w‖ < 4) : Q w = 0 := by
  by_contra ne
  obtain ⟨g,an,inj,s,dis,gw,dg⟩ := exterior_disk h.inside lo hi
  obtain ⟨δ,a,t,r⟩ := h.distance
  let C := 16*constant q b δ
  let D := π * ‖deriv g 0‖^2 * ‖Q w‖
  have u : 0 ≤ C := mul_nonneg (by norm_num) (constant_nn _ _ _)
  have l : 0 < D := by unfold D; positivity
  obtain ⟨m,lt⟩ := exists_nat_gt (max (0:ℝ) (C*((16+8*q)*π)/D))
  have b0 := (le_max_left _ _).trans_lt lt
  have m0 : 0 < m := by exact_mod_cast b0
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have j := (div_lt_iff₀ l).mp ((le_max_right _ _).trans_lt lt)
  let V := fun X ↦ C*cost q (point c p) m X
  have v : Charge V := (charge _ _ _).scale u
  have sm := fun z hz ↦ (s z hz).2
  have k := v.finite dis (pulls_meas an inj) (fun i ↦ pulls_sub h.inside i sm) (m^3)
  have w1 (i : ℕ) (e : i ∈ Finset.range (m^3)) : D ≤ V (pulls c g i) := by
    unfold D
    rw [← gw]
    apply paid_pullback h.inside v (h.pays uQ a t m1) inv i an inj sm
      (fun z hz ↦ ⟨0,(s z hz).1⟩)
    rintro z ⟨y,hy,ey⟩ i' l'
    have i1 : (i:ℝ)+1 ≤ m^3 := by exact_mod_cast (Finset.mem_range.mp e)
    exact (div_le_div_of_nonneg_left a.le (by positivity) i1).trans
      (r i z (by rw [← ey]; exact (s y hy).1) i' l')
  have w2 := (Finset.sum_le_sum w1).trans k
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow] at w2
  have w3 := w2.trans (mul_le_mul_of_nonneg_left (total q (point c p) b0) u)
  linarith [mul_lt_mul_of_pos_right j (sq_pos_of_pos b0)]

public theorem no_invariant (b : ℕ → ℂ) :
    let Q := differential q (point c p) b
    ¬ ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x) := by
  intro Q inv
  apply double_pole (p:=point c p) h.pos b _ (fun _ ↦ h.annulus_zero
    (b:=b) (fun _ _ _ ↦ diff_size b) inv)
  rintro z t i _ rfl
  linarith [h.norm i]

end Orbit

end NeutralCycle

end
end MandelbrotArea.Periods
