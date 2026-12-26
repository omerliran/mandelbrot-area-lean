module

public import KB.RateSeed
public import KB.RatePairing
public import KB.RateDefect
public import KB.Phases

/-!
# From mass loss to shrinking parameter disks

The velocity pairing of the three-mark seed has norm ‖c‖² throughout
the forward orbit of the differential. The Cauchy estimate and the
finite pairing bound turn any uniform mass loss into a scale estimate.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Function Metric
open scoped Classical
open MLC.Quad (push)

namespace MandelbrotArea.Kurik.Rate

variable {c : ℂ} {N : ℕ} {r : ℝ}

theorem Phases.injective (P : Phases c) : Injective (x c) := by
  intro i j h
  by_contra ne
  let n := max i j + 1
  have hm : StrictMono P.p := strictMono_nat_of_lt_succ P.lt
  have hn : n ≤ P.p n := hm.id_le n
  have he : i % P.p n ≠ j % P.p n := by
    rwa [Nat.mod_eq_of_lt (show i < P.p n by unfold n at *; omega),
      Nat.mod_eq_of_lt (show j < P.p n by unfold n at *; omega)]
  have S := P.sep n i j he _ (P.mem n i) _ (P.mem n j)
  rw [h, sub_self, norm_zero] at S
  exact (not_lt_of_ge S) (mul_pos P.pos ((P.size n i).trans_le (le_max_left _ _)))

theorem Phases.nonreturn (P : Phases c) (i : ℕ) (hi : 0 < i) : x c i ≠ 0 :=
  fun hx => hi.ne' (P.injective (hx.trans (x_zero c).symm))

theorem Phases.c_ne (P : Phases c) : c ≠ 0 := by
  simpa using P.nonreturn 1 (by decide)

theorem pairScale.velocity (h : pairScale c N r) (hr : 0 < r)
    (hinj : Injective (x c)) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    ‖v c i - v c j‖ ≤ (1 / (4 * r)) * ‖x c i - x c j‖ := by
  let F : ℂ → ℂ := fun u => (x u i - x u j) / (x c i - x c j) - 1
  have hd : Differentiable ℂ F :=
    (((diff_x i).sub (diff_x j)).div_const _).sub_const _
  have hder : HasDerivAt F ((v c i - v c j) / (x c i - x c j)) c :=
    (((diff_x i c).hasDerivAt.sub (diff_x j c).hasDerivAt).div_const _).sub_const _
  have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd.diffContOnCl
    (C := (1:ℝ)/4) (c := c) (fun z hz => h i j hij hj z (sphere_subset_closedBall hz))
  rw [hder.deriv, norm_div] at H
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij.ne))
  rw [show (1:ℝ) / (4 * r) = 1 / 4 / r by ring]
  exact (div_le_iff₀ hn).mp H

theorem pairScale.le_mass (h : pairScale c N r) (hr : 0 < r)
    (hinj : Injective (x c)) {L : ℂ} {Q : ℂ → ℂ} (hw : Witness c N L Q)
    (hi : Integrable Q) : 4 * r * ‖L‖ ≤ mass Q := by
  have hvel : ∀ i j : Fin N, ‖v c i.val - v c j.val‖ ≤
      1 / (4 * r) * ‖x c i.val - x c j.val‖ := by
    intro i j
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact h.velocity hr hinj hlt j.isLt.le
    · simp [he]
    · rw [norm_sub_rev, norm_sub_rev (x c i.val)]
      exact h.velocity hr hinj hgt i.isLt.le
  have H := hw.norm_le_mass_of_lip (fun _ _ he => Fin.ext (hinj he)) (by positivity) hvel hi
  rwa [one_div, le_inv_mul_iff₀ (by positivity : 0 < 4 * r)] at H

def advancing (c : ℂ) (N : ℕ) : ℂ → ℂ := (push c)^[N - 3] (seed c)

theorem Phases.advancing_data (P : Phases c) (N : ℕ) :
    Measurable (advancing c N) ∧ Integrable (advancing c N) ∧
      mass (advancing c N) ≤ mass (seed c) :=
  iterate_push_data c (measurable_seed c)
    (integrable_seed P.c_ne (P.nonreturn 2 (by decide))) (N - 3)

theorem Phases.advancing_witness (P : Phases c) (hN : 3 ≤ N) :
    Witness c N (-(c ^ 2)) (advancing c N) := by
  have H := seed_preserves_pairing P.nonreturn (N-3)
  rw [show 3 + (N-3) = N by omega] at H
  exact H

theorem Phases.scale_le (P : Phases c) (hN : 3 ≤ N)
    (h : pairScale c N r) (hr : 0 < r) :
    4 * r * ‖c‖ ^ 2 ≤ mass (advancing c N) := by
  simpa only [norm_neg, norm_pow] using
    h.le_mass hr P.injective (P.advancing_witness hN) (P.advancing_data N).2.1

end MandelbrotArea.Kurik.Rate
