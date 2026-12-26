module

public import MandelbrotArea.StationaryClosure
public import MandelbrotArea.StationaryNearby
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Large injectivity disks and concentration of singular multipliers at one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {r₀ : ℕ → ℝ} {h l : ℕ} {η : ℝ}

namespace Sample

/-- A choice uniform over the period, parameter and marking. -/
public theorem uniformize {P : Sample → Prop}
    (h : ∀ A : ℕ → Sample, ∀ U : Ultrafilter ℕ,
      Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ℕ) (𝓝 1) →
      ∀ᶠ i in (U : Filter ℕ), P (A i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Sample, ‖S.μ‖ < 1 + δ → P S := by
  by_contra! no
  choose A hi bad using fun i : ℕ ↦ no (1 / ((i:ℝ)+1)) (by positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have lim : Tendsto (fun i : ℕ ↦ 1 + 1/((i:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have mu : Tendsto (fun i ↦ ‖(A i).μ‖) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun i ↦ (A i).lo.le) (fun i ↦ (hi i).le)
  obtain ⟨i,t⟩ := (h A U (mu.mono_left (Ultrafilter.of_le _))).exists
  exact bad i t

/-- For small enough multiplier excess depending only on the prescribed
enlargement, every mark admits that injectivity disk in its frame. -/
public theorem uniform_disks (rp : 1 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Sample, ‖S.μ‖ < 1 + δ →
      ∀ k < S.p, InjOn S.F (ball (S.X k) (R*S.r k)) := by
  apply uniformize
  intro A U mu
  filter_upwards [large_return (A := A) (U := U) mu
    (show 2 ≤ 2048 * R by linarith)] with i u k hk
  let S := A i
  exact propagate S.e S.lo.le S.hi S.s S.fr S.hh hk (by linarith)
    (u.mono (ball_subset_ball (by change 128*R*S.r S.h ≤ 2048*R*S.r S.h/16; linarith)))

/-- The absolute value tending to one forces the complex multiplier
itself to tend to the positive unit. -/
public theorem concentrate (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Sample, ‖S.μ‖ < 1 + δ → ‖S.μ - 1‖ < ε := by
  let R := 64 + 512 / ε
  have big : 64 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨δ,d,b⟩ := uniform_disks (show 1 ≤ R by linarith)
  refine ⟨δ,d,fun S m ↦ (S.near_one big (b S m)).trans_lt ?_⟩
  rw [div_lt_iff₀ (show 0 < R by linarith),mul_comm,← div_lt_iff₀ ep]
  exact lt_add_of_pos_left _ (by norm_num)

public theorem growing {ι : Type*} {A : ι → Sample} {l : Filter ι}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1)) (rp : 1 ≤ R) :
    ∀ᶠ i in l, ∀ k < (A i).p, InjOn (A i).F (ball ((A i).X k) (R*(A i).r k)) := by
  obtain ⟨δ,d,b⟩ := uniform_disks rp
  exact (mu.eventually (gt_mem_nhds (lt_add_of_pos_right 1 d))).mono (fun i h ↦ b (A i) h)

public theorem complex_limit {ι : Type*} {A : ι → Sample} {l : Filter ι}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1)) :
    Tendsto (fun i ↦ (A i).μ) l (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,d,b⟩ := concentrate ep
  filter_upwards [mu.eventually (gt_mem_nhds (lt_add_of_pos_right 1 d))] with i hi
  rw [dist_eq_norm]
  exact b (A i) hi

end Sample

/-- Away from the multiplier 1 there is a uniform annulus of regular
repelling values, valid simultaneously for all periods. -/
public theorem regular_away (ep : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ ∀ {c z : ℂ} {n : ℕ}, ExactMark c z (n+1) →
      1 < ‖mulAt c z (n+1)‖ → ‖mulAt c z (n+1)‖ < R → ε ≤ ‖mulAt c z (n+1)-1‖ →
      Bijective (fderiv ℂ (cycleSystem n) (c,z)) := by
  obtain ⟨δ,d,b⟩ := Sample.concentrate ep
  refine ⟨min 2 (1+δ),lt_min (by norm_num) (lt_add_of_pos_right _ d),?_⟩
  intro c z n e lo hi away
  obtain ⟨small,l⟩ := lt_min_iff.mp hi
  by_contra no
  obtain ⟨S,rfl,rfl,v⟩ := sample e lo small.le no
  rw [← v] at l away
  exact away.not_gt (b S l)

end
end MandelbrotArea.Periods.Stationary
