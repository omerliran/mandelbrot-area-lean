module

public import KB.RatePatch

/-! # Two inverse branches of the same iterate over the test disk -/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} {P : Phases c}

theorem fold_formula (P : Phases c) (n : ℕ) (z : ℂ) :
    (MLC.f c)^[P.p n] ((P.rad n : ℂ) * z) =
      (P.rad n : ℂ) * P.tailPoly n (z^2) := by
  rw [tailPoly, mul_div_cancel₀ _ (P.rad_ne n)]
  conv_lhs => rw [← Nat.sub_add_cancel (P.positive_period n), iterate_succ_apply]
  simp only [MLC.f, mul_pow, add_comm]

namespace Landing

variable {H : P.Landing} {B : Set ℂ} {U : ℕ → ℂ → ℂ} {V : ℂ → ℂ}
    (C : H.Cut) (S : Sheet B P.clearance U V)

namespace Cut

def input (i : ℕ) (z : ℂ) := (C.θ i : ℂ) * S.root i z

def branch (i : ℕ) := H.W (C.φ i) ∘ C.input S i

def length (i : ℕ) := H.t (C.φ i) + P.p (C.n i) + 1

theorem input_diff (i : ℕ) : DifferentiableOn ℂ (C.input S i) B :=
  (S.analytic i).const_mul _

theorem input_inj (i : ℕ) : InjOn (C.input S i) B :=
  fun _ hx _ hy h => S.inj_root i hx hy
    (mul_left_cancel₀ (show (C.θ i : ℂ) ≠ 0 by exact_mod_cast (C.scale i).ne') h)

theorem eventually_input {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, MapsTo (C.input S i) B (ball 0 ε) := by
  obtain ⟨A, ha, hb⟩ := S.bdd
  filter_upwards [C.small.eventually (gt_mem_nhds (div_pos hε ha))] with i h
  intro z hz
  rw [mem_ball_zero_iff, input, norm_mul, Complex.norm_real, Real.norm_of_nonneg (C.scale i).le]
  exact (mul_le_mul_of_nonneg_left (hb i z hz) (C.scale i).le).trans_lt
    ((lt_div_iff₀ ha).mp h)

theorem input_zero {z : ℂ} (hz : z ∈ B) :
    Tendsto (fun i => C.input S i z) atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun _ hε =>
    (C.eventually_input S hε).mono fun _ hi => mem_ball.mp (hi hz)

theorem branch_data {i : ℕ} (hm : MapsTo (C.input S i) B (ball 0 C.r)) :
    DifferentiableOn ℂ (C.branch S i) B ∧ InjOn (C.branch S i) B ∧
      MapsTo (C.branch S i) B C.K := by
  have h := hm.mono_right (ball_subset_ball C.le)
  exact ⟨(H.hol _).comp (C.input_diff S i) h, (H.inj _).comp (C.input_inj S i) h,
    (C.maps i).comp hm⟩

theorem branch_formula {i : ℕ} (hm : MapsTo (C.input S i) B (ball 0 C.r))
    {z : ℂ} (hz : z ∈ B) :
    let T := H.S.test (C.φ i)
    (MLC.f c)^[C.length i] (observerMap T.E T.z (C.branch S i z)) =
      MLC.f c ((P.rad (C.n i) : ℂ) * P.tailPoly (C.n i) (U i z)) := by
  have h : C.input S i z ∈ ball (0:ℂ) H.r := ball_subset_ball C.le (hm hz)
  have hp : (P.rad (H.m (C.φ i)) : ℂ) * C.input S i z =
      (P.rad (C.n i) : ℂ) * S.root i z := by
    rw [input, ← mul_assoc, ← Complex.ofReal_mul, C.power]
  change (diam (P.X (H.m (C.φ i)) 0) : ℂ) * C.input S i z =
    (P.rad (C.n i) : ℂ) * S.root i z at hp
  dsimp only [length, branch, comp_apply]
  rw [iterate_succ_apply', Nat.add_comm (H.t (C.φ i)), iterate_add_apply,
    H.branch _ _ h, hp, P.fold_formula, S.sq _ _ hz]

end Cut

theorem Profile.common_target (D : H.Profile)
    (X : Sheet B P.clearance (fun i => (D.F i).X) D.X)
    (Y : Sheet B P.clearance (fun i => (D.F i).Y) D.Y)
    {i : ℕ} (hX : MapsTo (D.C.input X i) B (ball 0 D.C.r))
    (hY : MapsTo (D.C.input Y i) B (ball 0 D.C.r))
    {z : ℂ} (hz : z ∈ B) :
    let T := H.S.test (D.C.φ i)
    (MLC.f c)^[D.C.length i] (observerMap T.E T.z (D.C.branch X i z)) =
      (MLC.f c)^[D.C.length i] (observerMap T.E T.z (D.C.branch Y i z)) := by
  have hf := ball_subset_ball (by linarith [P.clearance_pos] :
    P.clearance / 4 ≤ P.clearance) (X.sub hz)
  refine (D.C.branch_formula X hX hz).trans (Eq.trans ?_ (D.C.branch_formula Y hY hz).symm)
  rw [(D.F i).xt z hf, (D.F i).yt z hf, mul_neg]
  simp only [MLC.f, neg_sq]

end Landing
end MandelbrotArea.Kurik.Rate.Phases
