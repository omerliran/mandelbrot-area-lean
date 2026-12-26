module

public import KB.RateScale

/-!
# A geometric rate for parameter secants from one fixed push estimate

The loss is needed only for one orbit of a rational differential. A
bound on this orbit at an arithmetic progression of levels already
supplies arbitrarily late records for a geometric weight.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Function Filter
open scoped Classical Topology
open MLC.Quad (push)

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c) {d : ℕ} {κ : ℝ}

def BlockLoss (d : ℕ) (κ : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    mass (advancing c (P.p (n+d))) ≤ κ * mass (advancing c (P.p n))

theorem advance_between {n m : ℕ} (hn : 3 ≤ n) (hle : n ≤ m) :
    advancing c (P.p m) =
      (push c)^[P.p m - P.p n] (advancing c (P.p n)) := by
  have h := strictMono_nat_of_lt_succ P.lt
  have ha : 3 ≤ P.p n := hn.trans (h.id_le n)
  have hb := h.monotone hle
  rw [advancing, advancing, ← iterate_add_apply]
  congr 2
  omega

theorem geometric_mass (h : P.BlockLoss d κ) (hκ : 0 ≤ κ) (j : ℕ) :
    mass (advancing c (P.p (3 + j * d))) ≤ κ ^ j * mass (seed c) := by
  induction j with
  | zero =>
    rw [zero_mul, pow_zero, one_mul]
    exact (P.advancing_data _).2.2
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ', mul_assoc]
    exact (h _ (by omega)).trans (mul_le_mul_of_nonneg_left ih hκ)

theorem geometric_scale (h : P.BlockLoss d κ) (hκ : 0 ≤ κ) (j : ℕ)
    {r : ℝ} (hs : pairScale c (P.p (3 + j * d)) r) (hr : 0 < r) :
    r ≤ κ ^ j * (mass (seed c) / (4 * ‖c‖ ^ 2)) := by
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr P.c_ne
  have hn : 3 ≤ P.p (3 + j * d) :=
    (Nat.le_add_right 3 _).trans ((strictMono_nat_of_lt_succ P.lt).id_le _)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [show r * (4 * ‖c‖ ^ 2) = 4 * r * ‖c‖ ^ 2 by ring]
  exact (P.scale_le hn hs hr).trans (P.geometric_mass h hκ j)

theorem weighted_decay (h : P.BlockLoss d κ) (hκ : 0 ≤ κ) (hk : κ < 1)
    (ρ : ℕ → ℝ) (hs : ∀ n, pairScale c (P.p n) (ρ n)) (hr : ∀ n, 0 < ρ n) :
    ∃ γ : ℝ, 1 < γ ∧ Tendsto (fun j : ℕ => γ ^ (3+j*d) * ρ (3+j*d)) atTop (𝓝 0) := by
  have he : ∀ᶠ y : ℝ in 𝓝[>] (1 : ℝ), y^d * κ < 1 := by
    have hc : Continuous (fun y : ℝ => y^d * κ) := by fun_prop
    exact (hc.continuousWithinAt (x := 1) (s := Ioi 1)).eventually
      (gt_mem_nhds (show 1^d * κ < 1 by simpa using hk))
  have hrgt : ∀ᶠ y : ℝ in 𝓝[>] (1 : ℝ), 1 < y := self_mem_nhdsWithin
  obtain ⟨γ, hγ, hb⟩ := (hrgt.and he).exists
  change 1 < γ at hγ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let C := mass (seed c) / (4 * ‖c‖ ^ 2)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ γ ^ d * κ) hb).mul_const (γ ^ 3 * C)
  rw [zero_mul] at ht
  refine ⟨γ, hγ, squeeze_zero (fun j => mul_nonneg (by positivity) (hr _).le)
    (fun j => ?_) ht⟩
  refine (mul_le_mul_of_nonneg_left (P.geometric_scale h hκ j (hs _) (hr _))
    (pow_nonneg hγ0.le (3+j*d))).trans_eq ?_
  change γ^(3+j*d) * (κ^j * C) = (γ^d * κ)^j * (γ^3 * C)
  rw [pow_add, Nat.mul_comm j d, pow_mul, mul_pow]
  ring

end MandelbrotArea.Kurik.Rate.Phases
