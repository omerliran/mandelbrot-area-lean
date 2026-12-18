module

public import MandelbrotArea.ThetaFour
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One-sided data for the imaginary residues

The fourth-root transform needs a negative copy of F(1).
The same upper area count occurs twice. Combining its terms
first restores a one-sided approximation, with no assumption on
the exceptional set.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm PureZeta MeasureTheory Periods

@[expose] public def cover (n : ℕ) := 36*4^n - countOut n
@[expose] public def oddRaw (n : ℕ) := 4*countOut n + byPi cover n
@[expose] public def oddInput := reduce oddRaw 129

@[expose] public def cover_rows : MapsRows cover :=
  fun x ↦ ((Pack.const x.len 36).mul (x.pow 4)).sub (programOut x)

@[expose] public def odd_rows : MapsRows oddInput :=
  subtract_map (fun x ↦ (multiply_map programOut 4 x).add (divide_map cover_rows x)) 129

public lemma cover_eq (n : ℕ) : mass cover n = 36 - mass countOut n := by
  have k : mass countOut n ≤ 36 := by
    linarith [certified_out.bound n,measureReal_nonneg (μ:=volume) (s:=M)]
  rw [mass,div_le_iff₀ (by positivity)] at k
  have u : countOut n ≤ 36*4^n := by exact_mod_cast k
  rw [mass,cover,Nat.cast_sub u,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    sub_div,mul_div_cancel_right₀ _ (by positivity)]
  rfl

public lemma cover_limit : Tendsto (mass cover) atTop (𝓝 (volume.real M)) := by
  have h := certified_out.limit.const_sub 36
  rw [sub_sub_cancel] at h
  exact h.congr fun n ↦ (cover_eq n).symm

public lemma odd_eq (n : ℕ) : mass oddRaw n = 4 * mass countOut n + mass (byPi cover) n := by
  simp [mass,oddRaw,add_div,mul_div_assoc]

public lemma odd_limit : Tendsto (mass oddRaw) atTop
    (𝓝 (4*(36-volume.real M) + volume.real M/π)) := by
  have a := cover_limit.div high_limit Real.pi_pos.ne'
  have t := a.sub unit_zero
  rw [sub_zero] at t
  have b := tendsto_of_tendsto_of_tendsto_of_le_of_le t a
    (fun n ↦ (divide_bounds cover n).2) (fun n ↦ (divide_bounds cover n).1)
  exact ((certified_out.limit.const_mul 4).add b).congr fun n ↦ (odd_eq n).symm

public lemma odd_bound (n : ℕ) :
    mass oddRaw n ≤ 4*(36-volume.real M) + volume.real M / mass upperPi n := by
  rw [odd_eq]
  refine (add_le_add le_rfl (divide_bounds _ _).1).trans ?_
  have t : 0 < mass upperPi n := Real.pi_pos.trans_le (encloses n).2
  rw [cover_eq]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr (certified_out.bound n))
    (show 0 ≤ 4*mass upperPi n-1 by linarith [(encloses n).2,Real.pi_gt_three])]

public lemma area_lt : volume.real M < 3.15 := by
  rw [area_endpoint]
  linarith [Real.pi_lt_d2,mul_nonneg Real.pi_pos.le (show 0 ≤ F 1 by linarith [F_lower])]

public lemma combined_positive : 1 < 16 - 4*volume.real M - F 1 := by
  have j : 0 ≤ π * (1 - F 1) := area_endpoint ▸ measureReal_nonneg (μ:=volume) (s:=M)
  have w : F 1 ≤ 1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right j Real.pi_pos)
  linarith [area_lt]

public lemma odd_identity :
    4*(36-volume.real M) + volume.real M/π = 129 + (16 - 4*volume.real M - F 1) := by
  have e : volume.real M/π = 1 - F 1 := by
    rw [area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  rw [e]
  ring

public theorem odd_below : Below oddInput (16 - 4*volume.real M - F 1) := by
  have a : Below oddRaw (4*(36-volume.real M) + volume.real M/π) :=
    ⟨odd_limit,fun n ↦ (odd_bound n).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left measureReal_nonneg Real.pi_pos (encloses n).2))⟩
  rw [odd_identity] at a
  have t := a.subtract 129 (by push_cast; linarith [combined_positive])
  push_cast at t
  rwa [add_sub_cancel_left] at t

end
end MandelbrotArea.LatticeTheta
