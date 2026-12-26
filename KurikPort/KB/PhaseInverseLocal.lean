module

public import KB.PhaseInverseGeometry
public import KB.PhaseInverseNest
public import MLC.NoTwins

/-!
# Inverse branches through an entire connected descendant

The output phase is central. The tail is shorter than the period, so its
critical values all miss a disk of uniform relative size. A prescribed
descendant has small enough image to fit inside the half disk.
-/

@[expose] public section
noncomputable section

open Set Function Metric Filter MLC
open scoped Topology

namespace MandelbrotArea.Kurik.Rate

/-- A holomorphic inverse of a prescribed iterate taking the image of
the selected point back to that point. -/
structure IsPhaseInverse (c : ℂ) (t : ℕ) (z : ℂ) (R : ℝ) (G : ℂ → ℂ) : Prop where
  pos : 0 < R
  diff : DifferentiableOn ℂ G (ball ((f c)^[t] z) R)
  inv : LeftInvOn (f c)^[t] G (ball ((f c)^[t] z) R)
  through : G ((f c)^[t] z) = z

variable {c : ℂ} {z : ℂ} {t : ℕ} {R : ℝ} {G : ℂ → ℂ}

theorem IsPhaseInverse.inj (H : IsPhaseInverse c t z R G) :
    InjOn G (ball ((f c)^[t] z) R) :=
  H.inv.injOn

theorem IsPhaseInverse.deriv_mul (H : IsPhaseInverse c t z R G) :
    ‖deriv (f c)^[t] z‖ * ‖deriv G ((f c)^[t] z)‖ = 1 := by
  let a := (f c)^[t] z
  have hc := (((Quad.differentiable_f c).iterate t (G a)).hasDerivAt).comp a
    (H.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self H.pos))).hasDerivAt
  have he : ((f c)^[t] ∘ G) =ᶠ[𝓝 a] id :=
    eventually_of_mem (ball_mem_nhds a H.pos) fun _ hu => H.inv hu
  have h := congrArg (fun v : ℂ => ‖v‖)
    (hc.unique ((hasDerivAt_id a).congr_of_eventuallyEq he))
  simpa only [a, H.through, norm_mul, norm_one] using h

namespace Phases

variable (P : Phases c) {m n i : ℕ}

/-- Radius in the original complex plane. -/
def inverseDisk (n : ℕ) : ℝ := P.inverseRadius * diam (P.X n 0)

theorem inverseDisk_pos (n : ℕ) : 0 < P.inverseDisk n :=
  mul_pos P.inverseRadius_pos (P.size n 0)

/-- This exists through every point, including points outside the
postcritical set. The endpoint can be any central residue. -/
theorem exists_phase_branch (ht : t < P.p n) (hi : P.p n ∣ i + t)
    (hz : z ∈ P.X n i) : ∃ G, IsPhaseInverse c t z (P.inverseDisk n) G := by
  have ha : (f c)^[t] z ∈ P.X n 0 := P.inv_phase_central hi ▸ P.inv_phase_map hz t
  obtain ⟨G, hd, hr, hx⟩ := Quad.NT.exists_inverse_branch c (P.inverseDisk_pos n)
    t z (P.inverse_avoids_critical ht ha) (mem_ball_self (P.inverseDisk_pos n))
  exact ⟨G, P.inverseDisk_pos n, hd, fun _ hu => hr _ hu, hx⟩

/-- An upper estimate valid without any descendant assumption. If the
derivative were larger, the quarter disk would contain the entire input
phase. Its image would have less than the central diameter. -/
theorem phase_inverse_upper (hi : P.p n ∣ i + t) (hz : z ∈ P.X n i)
    (H : IsPhaseInverse c t z (P.inverseDisk n) G) :
    P.inverseDisk n * ‖deriv G ((f c)^[t] z)‖ ≤ 4 * diam (P.X n i) := by
  by_contra! h
  have he := (P.inv_phase_image n i t).trans (P.inv_phase_central hi)
  have hin : P.X n 0 ⊆ closedBall ((f c)^[t] z) (P.inverseDisk n) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := he.symm ▸ hw
    have hv' : v ∈ ball (G ((f c)^[t] z))
        (P.inverseDisk n * ‖deriv G ((f c)^[t] z)‖ / 4) := by
      rw [H.through, mem_ball]
      exact (dist_le_diam_of_mem (P.compact n i).isBounded hv hz).trans_lt (by linarith)
    obtain ⟨u, hu, rfl⟩ := koebe.quarter H.pos H.diff H.inj hv'
    rw [H.inv hu]
    exact ball_subset_closedBall hu
  have hm := diam_le_of_subset_closedBall H.pos.le hin
  have hb : P.inverseDisk n ≤ 1 / 4 * diam (P.X n 0) :=
    mul_le_mul_of_nonneg_right P.inverseRadius_le diam_nonneg
  linarith [P.size n 0]

/-- At the designated small depth the branch through any point of the
descendant is the inverse on the entire descendant. In particular this
pins both prescribed orbit marks in it, even when neither is the center. -/
theorem phase_inverse_pins (hi : P.p m ∣ i + t) (hz : z ∈ P.X (m + P.inverseDepth) i)
    (H : IsPhaseInverse c t z (P.inverseDisk m) G) :
    LeftInvOn G (f c)^[t] (P.X (m + P.inverseDepth) i) ∧
    diam (P.X m i) ≤ 64 * P.A ^ P.inverseDepth * ‖deriv G ((f c)^[t] z)‖ *
      diam (P.X m 0) := by
  let D := P.X (m + P.inverseDepth) i
  let E := P.X (m + P.inverseDepth) (i + t)
  let F := (f c)^[t]
  have him : F '' D = E := P.inv_phase_image _ _ _
  have hf : MapsTo F D E := fun _ hu => him ▸ mem_image_of_mem F hu
  have hsmall : diam E < P.inverseDisk m / 2 := by
    have h := P.inverseDepth_small m (i+t)
    rw [P.inv_phase_central hi] at h
    exact h
  have hE : IsCompact E := P.compact _ _
  have hsub : E ⊆ ball (F z) (P.inverseDisk m / 2) := fun _ hv =>
    mem_ball.mpr ((dist_le_diam_of_mem hE.isBounded hv (hf hz)).trans_lt hsmall)
  have hpin : LeftInvOn G F D := inverse_pins_continuum H.diff H.inv
    (P.conn _ _).isPreconnected hE
    (hsub.trans (ball_subset_ball (half_lt_self H.pos).le)) hf (hf hz) (H.through.symm ▸ hz)
  have heq : G '' E = D := by
    rw [← him, image_image]
    exact (Set.EqOn.image_eq (show EqOn (fun u => G (F u)) id D from hpin)).trans
      (image_id D)
  have hdiam := (inverse_diameters H.pos H.diff H.inj (P.compact _ _) hE (hf hz) hsub heq).1
  have hE' : diam E ≤ diam (P.X m 0) := by
    rw [← P.inv_phase_central hi]
    exact diam_mono (P.inv_phase_sub (Nat.le_add_right m P.inverseDepth) _) (P.compact _ _).isBounded
  refine ⟨hpin, (P.inv_phase_step m P.inverseDepth i).trans ?_⟩
  have hA := pow_nonneg (zero_le_one.trans P.one) P.inverseDepth
  refine (mul_le_mul_of_nonneg_left (hdiam.trans
    (mul_le_mul_of_nonneg_left hE' (by positivity))) hA).trans_eq ?_
  ring

/-- A derivative bound on the regular terminal part of a coarser return.
Level zero also works for short initial chains since then the tail is empty. -/
theorem regular_phase_derivative
    (hdepth : m = 0 ∨ m + P.inverseDepth ≤ n)
    (ht : t < P.p m) (hi : P.p m ∣ i + t) (hz : z ∈ P.X n i) :
    ‖deriv (f c)^[t] z‖ * diam (P.X m i) ≤
      64 * P.A ^ P.inverseDepth * diam (P.X m 0) := by
  rcases hdepth with h | h
  · subst m
    rw [P.start] at ht
    have ht' : t = 0 := by omega
    have h1 : 1 ≤ P.A ^ P.inverseDepth := one_le_pow₀ P.one
    rw [ht', iterate_zero, deriv_id, norm_one, one_mul,
      P.congr 0 i 0 (by rw [P.start, Nat.mod_one, Nat.mod_one])]
    exact le_mul_of_one_le_left diam_nonneg (by linarith)
  have hm : m ≤ n := (Nat.le_add_right m _).trans h
  obtain ⟨G, H⟩ := P.exists_phase_branch ht hi (P.inv_phase_sub hm i hz)
  have hd := (P.phase_inverse_pins hi (P.inv_phase_sub h i hz) H).2
  refine (mul_le_mul_of_nonneg_left hd (norm_nonneg (deriv (f c)^[t] z))).trans_eq ?_
  calc
    _ = (‖deriv (f c)^[t] z‖ * ‖deriv G ((f c)^[t] z)‖) *
        (64 * P.A ^ P.inverseDepth * diam (P.X m 0)) := by ring
    _ = _ := by rw [H.deriv_mul, one_mul]

end Phases
end MandelbrotArea.Kurik.Rate
