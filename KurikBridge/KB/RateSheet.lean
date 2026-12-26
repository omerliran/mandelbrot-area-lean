module

public import KB.RateProfile

/-!
# A fixed test disk for both square roots

The disk lies in the punctured domain where neither limiting function
vanishes. The two square roots can be chosen independently at every
index. Their values are bounded by Koebe, and their signs disappear
from the squared derivative formula.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

structure Sheet (B : Set ℂ) (R : ℝ) (U : ℕ → ℂ → ℂ) (V : ℂ → ℂ) where
  root : ℕ → ℂ → ℂ
  openB : IsOpen B
  sub : B ⊆ ball 0 (R / 4)
  diff : ∀ i, DifferentiableOn ℂ (U i) (ball 0 R)
  inj : ∀ i, InjOn (U i) (ball 0 R)
  nonzero : ∀ i, ∀ z ∈ B, U i z ≠ 0
  tends : TendstoLocallyUniformlyOn U V atTop (ball 0 (R / 4))
  hol : DifferentiableOn ℂ V (ball 0 (R / 4))
  nz : ∀ z ∈ B, V z ≠ 0
  analytic : ∀ i, DifferentiableOn ℂ (root i) B
  sq : ∀ i, ∀ z ∈ B, root i z ^ 2 = U i z
  bdd : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ z ∈ B, ‖root i z‖ ≤ C

variable {B : Set ℂ} {R : ℝ} {U : ℕ → ℂ → ℂ} {V : ℂ → ℂ}

theorem exists_sheet {a : ℂ} {r A : ℝ} (hr : 0 < r) (hR : 0 < R) (ha : 0 < A)
    (hs : ball a r ⊆ ball (0 : ℂ) (R/4))
    (hd : ∀ i, DifferentiableOn ℂ (U i) (ball 0 R))
    (hi : ∀ i, InjOn (U i) (ball 0 R))
    (hn : ∀ i, ∀ z ∈ ball a r, U i z ≠ 0)
    (hb : ∀ i, ‖U i 0‖ ≤ A) (hc : ∀ i, ‖deriv (U i) 0‖ ≤ A)
    (ht : TendstoLocallyUniformlyOn U V atTop (ball 0 (R/4)))
    (hv : DifferentiableOn ℂ V (ball 0 (R/4))) (hz : ∀ z ∈ ball a r, V z ≠ 0) :
    Nonempty (Sheet (ball a r) R U V) := by
  have hs' := hs.trans (ball_subset_ball (by linarith : R/4 ≤ R))
  choose S hS eS using fun i => MLC.Quad.NT.exists_sqrt hr ((hd i).mono hs') (hn i)
  refine ⟨⟨S, isOpen_ball, hs, hd, hi, hn, ht, hv, hz, hS, eS,
    1 + (64*A*R + A), by positivity, ?_⟩⟩
  intro i z hz'
  have hu := inverse_upper_growth hR (hd i) (hi i)
    (ball_subset_ball (by linarith : R/4 ≤ R/2) (hs hz')) (mem_ball_self (by positivity))
  have hh := hu.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hc i) (by norm_num))
    (mem_ball.mp (hs' hz')).le dist_nonneg (by positivity))
  have htri := dist_triangle (U i z) (U i 0) 0
  rw [dist_zero_right, dist_zero_right] at htri
  have hx : ‖S i z‖ ^ 2 ≤ 64 * A * R + A := by
    rw [← norm_pow, eS i z hz']
    exact htri.trans (add_le_add hh (hb i))
  nlinarith [sq_nonneg (‖S i z‖ - 1)]

namespace Sheet

variable (S : Sheet B R U V)

theorem inj_root (i : ℕ) : InjOn (S.root i) B := by
  have hsub : B ⊆ ball (0 : ℂ) R := by
    intro z hz
    have hr := mem_ball.mp (S.sub hz)
    exact mem_ball.mpr (by linarith [dist_nonneg (x := z) (y := (0:ℂ))])
  intro x hx y hy he
  apply S.inj i (hsub hx) (hsub hy)
  rw [← S.sq i x hx, ← S.sq i y hy, he]

theorem slope (i : ℕ) {z : ℂ} (hz : z ∈ B) :
    deriv (S.root i) z ^ 2 = deriv (U i) z ^ 2 / (4 * U i z) := by
  have hh := ((S.analytic i).differentiableAt (S.openB.mem_nhds hz)).hasDerivAt.pow 2
  have he : S.root i ^ 2 =ᶠ[𝓝 z] U i :=
    eventually_of_mem (S.openB.mem_nhds hz) fun y hy => S.sq i y hy
  have hne := S.nonzero i z hz
  rw [eq_div_iff (mul_ne_zero (by norm_num) hne), ← he.deriv_eq, hh.deriv]
  rw [← S.sq i z hz]
  norm_num
  ring

end Sheet
end MandelbrotArea.Kurik.Rate
