module

public import KB.RateNormal
public import KB.RateObserver

/-!
# Compactness at the selected observer

Distance convergence for the rescaled sets puts each compact disk of the
limiting complement into an observer window eventually. This supplies both
the area estimate and the absence of poles needed for analytic compactness.
The same subsequence retains the local defect estimates.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

/-- Values assigned at the poles of a finite differential are irrelevant
for holomorphy on their complement. -/
theorem Witness.differentiableOn_compl {c L : ℂ} {N : ℕ} {Q : ℂ → ℂ}
    (h : Witness c N L Q) : DifferentiableOn ℂ Q (marks c N)ᶜ := by
  obtain ⟨a, _, _, _, he⟩ := h
  have hd : DifferentiableOn ℂ (kernel (fun i : Fin N => x c i.val) a) (marks c N)ᶜ := by
    unfold kernel
    refine DifferentiableOn.fun_sum fun i _ => ?_
    refine (differentiableOn_const _).div (differentiableOn_id.sub (differentiableOn_const _)) ?_
    exact fun w hw => sub_ne_zero.mpr (fun e => hw ⟨i, e.symm⟩)
  exact hd.congr he

/-- The bound on a compact disk is inherited from one fixed window.
Only the mass inequality of the observer is used here. -/
theorem observer_localAreaBound {E : ℕ → Set ℂ} {z : ℕ → ℂ} {δ : ℕ → ℝ}
    {Q : ℕ → ℂ → ℂ} {D : ℕ → ℂ → ℝ} {A : Set ℂ}
    (o : ∀ i, Observer (E i) (fun w => ‖Q i w‖) (D i) (δ i) (z i))
    (hQ : ∀ i, Integrable (fun w => ‖Q i w‖))
    (hol : ∀ i, DifferentiableOn ℂ (Q i) (E i)ᶜ)
    (ha : IsClosed A) (hne : A.Nonempty)
    (hl : ∀ w ∈ Aᶜ, Tendsto (fun i => infDist w (observerMarks (E i) (z i)))
      atTop (𝓝 (infDist w A))) :
    LocalAreaBound (fun i w => Q i (observerMap (E i) (z i) w) / Q i (z i)) Aᶜ := by
  apply localAreaBound_of_closedBall ha.isOpen_compl
  intro x r _ hsub
  have hs (w : ℂ) (hw : w ∈ closedBall x r) :
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ infDist w (observerMarks (E i) (z i)) := by
    have hp := (ha.notMem_iff_infDist_pos hne).mp (hsub hw)
    exact ⟨infDist w A / 2, half_pos hp, (hl w (hsub hw)).eventually_const_le (half_lt_self hp)⟩
  obtain ⟨R, hR⟩ := eventually_observerWindow (isCompact_closedBall x r)
    (fun i => (o i).away) hs
  refine ⟨observerConstant R, ?_⟩
  filter_upwards [hR] with i hi
  have hmap : MapsTo (observerMap (E i) (z i)) (closedBall x r) (E i)ᶜ := by
    intro w hw he
    have hh := (hi (mem_image_of_mem _ hw)).2
    rw [infDist_zero_of_mem he, mul_zero] at hh
    exact (o i).away.not_ge hh
  have hdiff : Differentiable ℂ (observerMap (E i) (z i)) := by
    rw [funext (observerMap_eq (E i) (z i))]
    fun_prop
  refine ⟨((hol i).comp hdiff.differentiableOn hmap).div_const _, ?_⟩
  simp_rw [norm_div]
  exact (o i).scaled_mass_le (hQ i) (fun _ => norm_nonneg _) hi

/-- Analytic compactness of the normalized coefficients, with simultaneous
local decay of the defect. The normalization and the exclusion of zero from
the limiting marked set follow from the choice of observer. -/
theorem observer_normal_subseq {E : ℕ → Set ℂ} {z : ℕ → ℂ} {δ : ℕ → ℝ}
    {Q : ℕ → ℂ → ℂ} {D : ℕ → ℂ → ℝ} {A : Set ℂ}
    (o : ∀ i, Observer (E i) (fun w => ‖Q i w‖) (D i) (δ i) (z i))
    (hQ : ∀ i, Integrable (fun w => ‖Q i w‖))
    (hol : ∀ i, DifferentiableOn ℂ (Q i) (E i)ᶜ)
    (hDi : ∀ i, Integrable (D i)) (hD : ∀ i w, 0 ≤ D i w)
    (hδ : Tendsto δ atTop (𝓝 0)) (ha : IsClosed A) (hc : IsPreconnected Aᶜ)
    (hl : ∀ w, Tendsto (fun i => infDist w (observerMarks (E i) (z i)))
      atTop (𝓝 (infDist w A))) :
    ∃ (φ : ℕ → ℕ) (q : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ q Aᶜ ∧
      TendstoLocallyUniformlyOn
        (fun n w => Q (φ n) (observerMap (E (φ n)) (z (φ n)) w) / Q (φ n) (z (φ n)))
        q atTop Aᶜ ∧ q 0 = 1 ∧
      (∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ Aᶜ → ∃ w ∈ V, q w ≠ 0) ∧
      ∀ K : Set ℂ, IsCompact K → Disjoint K A →
        Tendsto (fun n => ∫ w in K, D (φ n) (observerMap (E (φ n)) (z (φ n)) w) /
          ‖Q (φ n) (z (φ n))‖) atTop (𝓝 0) := by
  have hdist : infDist 0 A = 1 := tendsto_nhds_unique (hl 0)
    (tendsto_const_nhds.congr fun i => (infDist_zero_observerMarks (o i).away).symm)
  have h0 : (0 : ℂ) ∈ Aᶜ := fun h => one_ne_zero (hdist.symm.trans (infDist_zero_of_mem h))
  have hne : A.Nonempty := by
    by_contra! he
    rw [he, infDist_empty] at hdist
    exact zero_ne_one hdist
  have harea := observer_localAreaBound o hQ hol ha hne (fun w _ => hl w)
  have hone : ∀ᶠ i in atTop, Q i (observerMap (E i) (z i) 0) / Q i (z i) = 1 :=
    Eventually.of_forall fun i => by
      rw [observerMap_zero, div_self (norm_pos_iff.mp (o i).positive)]
  obtain ⟨φ, q, hφ, hq, hlim, hq0, hp⟩ :=
    harea.subseq_normalized ha.isOpen_compl hc h0 hone
  refine ⟨φ, q, hφ, hq, hlim, hq0, hp, ?_⟩
  intro K hK hd
  exact (observer_compact_estimates o hQ hDi hD hδ hK ha hne hd
    (fun w _ => hl w)).2.comp hφ.tendsto_atTop

end MandelbrotArea.Kurik.Rate
