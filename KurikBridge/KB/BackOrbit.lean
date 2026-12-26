module

public import KB.BackRoot

/-!
# A coherent backward orbit over decreasing parameter disks

The radius is capped at an arbitrary initial R. Every strict drop
is witnessed by a point on the new circle in the older domain.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

structure BackBranch (j : ℕ) where
  r : ℝ
  y : ℂ → ℂ
  pos : 0 < r
  hol : DifferentiableOn ℂ y (ball c r)
  base : y c = P.back j
  nz : 0 < j → ∀ u ∈ ball c r, y u ≠ 0

variable {P} {j : ℕ}

namespace BackBranch

def Next (Y : P.BackBranch j) (Z : P.BackBranch (j+1)) : Prop :=
  Z.r ≤ Y.r ∧ (∀ u ∈ ball c Z.r, MLC.f u (Z.y u) = Y.y u) ∧
    (Z.r < Y.r → ∃ u ∈ sphere c Z.r, Y.y u = u)

theorem extend (Y : P.BackBranch j) : ∃ Z, Y.Next Z := by
  let q := fun u => Y.y u - u
  have hd : DifferentiableOn ℂ q (ball c Y.r) := Y.hol.sub differentiableOn_id
  have he : P.back (j+1) ^ 2 = q c := by
    have hh := P.f_back_succ j
    rw [show q c = Y.y c - c from rfl, Y.base]
    exact eq_sub_of_add_eq hh
  have hn : q c ≠ 0 := he ▸ pow_ne_zero 2 (P.back_ne_zero (Nat.succ_pos _))
  obtain ⟨r, hp, hr, hq, hb⟩ := first_zero_radius Y.pos hd.continuousOn hn
  obtain ⟨s, hs, hc, hsq⟩ := chosen_root hp (hd.mono (ball_subset_ball hr)) hq he
  have hnz : ∀ u ∈ ball c r, s u ≠ 0 := by
    intro u hu h
    exact hq u hu ((hsq u hu).symm.trans (by rw [h, zero_pow (by decide : (2:ℕ) ≠ 0)]))
  refine ⟨⟨r, s, hp, hs, hc, fun _ => hnz⟩, hr, ?_, ?_⟩
  · intro u hu
    change s u ^ 2 + u = Y.y u
    rw [hsq u hu]
    exact sub_add_cancel _ _
  · intro h
    obtain ⟨u, hu, he⟩ := hb h
    exact ⟨u, hu, sub_eq_zero.mp he⟩

end BackBranch

structure BackOrbit (P : Phases c) (R : ℝ) where
  B : ∀ j, P.BackBranch j
  start : (B 0).r = R
  zero : (B 0).y = fun _ => 0
  next : ∀ j, (B j).Next (B (j+1))

theorem back_orbit (P : Phases c) {R : ℝ} (hr : 0 < R) : Nonempty (P.BackOrbit R) := by
  let Z : P.BackBranch 0 :=
    ⟨R, fun _ => 0, hr, differentiableOn_const _, P.back_zero.symm,
      fun h => (lt_irrefl _ h).elim⟩
  let B : ∀ j, P.BackBranch j := Nat.rec Z (fun _ Y => Y.extend.choose)
  exact ⟨⟨B, rfl, rfl, fun j => (B j).extend.choose_spec⟩⟩

end MandelbrotArea.Kurik.Rate.Phases
