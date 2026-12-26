module

public import KB.RateLimitPhases
public import KB.RateNormalObserver
public import KB.RatePolesObserver

/-!
# A common subsequence for the moving poles, coefficients and defects

The first extraction gives a limiting set of normalized marks with
path-connected complement. On that complement the second extraction
gives a normalized holomorphic differential. Every further subsequence
retains all the conclusions, including decay of the defect on compacta.
-/

@[expose] public section
noncomputable section

open Set Function Metric MeasureTheory Filter
open scoped Classical Topology

namespace MandelbrotArea.Kurik.Rate

theorem exists_observerMarkLimit {E : ℕ → Set ℂ} {z : ℕ → ℂ}
    (hne : ∀ n, (E n).Nonempty) (hc : ∀ n, IsClosed (E n))
    (hd : ∀ n, 0 < infDist (z n) (E n))
    (hs : UniformDustChains (fun n => observerMarks (E n) (z n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : Set ℂ,
      MarkLimit (fun n => observerMarks (E (φ n)) (z (φ n))) A ∧
      infDist 0 A = 1 ∧ DustChains A := by
  let M := fun n => observerMarks (E n) (z n)
  have hm (n : ℕ) : (M n).Nonempty := by
    obtain ⟨a, ha⟩ := hne n
    obtain ⟨w, hw⟩ := (observerMap_bijective (hd n)).2 a
    exact ⟨w, show observerMap (E n) (z n) w ∈ E n by rwa [hw]⟩
  have hm' (n : ℕ) : IsClosed (M n) := by
    apply (hc n).preimage (f := observerMap (E n) (z n))
    unfold observerMap
    fun_prop
  obtain ⟨φ, hφ, A, hA⟩ := exists_markLimit (E := M) hm hm'
    (B := 1) (fun n => (infDist_zero_observerMarks (hd n)).le)
  have h0 : infDist 0 A = 1 := tendsto_nhds_unique (hA.pointwise 0)
    (tendsto_const_nhds.congr fun i => (infDist_zero_observerMarks (hd (φ i))).symm)
  exact ⟨φ, hφ, A, hA, h0,
    hA.dustChains (fun n => hm (φ n)) (fun n => hm' (φ n)) (hs.comp φ)⟩

/-- The joint limiting object for the observer step of the cancellation proof. -/
structure ObserverLimit (E : ℕ → Set ℂ) (z : ℕ → ℂ) (Q : ℕ → ℂ → ℂ) (D : ℕ → ℂ → ℝ)
    (A : Set ℂ) (q : ℂ → ℂ) : Prop where
  marks : MarkLimit (fun n => observerMarks (E n) (z n)) A
  distance : infDist 0 A = 1
  chains : DustChains A
  hol : DifferentiableOn ℂ q Aᶜ
  converges : TendstoLocallyUniformlyOn
    (fun n w => Q n (observerMap (E n) (z n) w) / Q n (z n)) q atTop Aᶜ
  unit : q 0 = 1
  patch : ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ Aᶜ → ∃ w ∈ V, q w ≠ 0
  defect : ∀ K : Set ℂ, IsCompact K → Disjoint K A →
    Tendsto (fun n => ∫ w in K, D n (observerMap (E n) (z n) w) / ‖Q n (z n)‖) atTop (𝓝 0)

namespace ObserverLimit

variable {E : ℕ → Set ℂ} {z : ℕ → ℂ} {Q : ℕ → ℂ → ℂ} {D : ℕ → ℂ → ℝ}
  {A : Set ℂ} {q : ℂ → ℂ}

theorem pathConnected (h : ObserverLimit E z Q D A q) : IsPathConnected Aᶜ :=
  isPathConnected_compl_of_chains h.marks.closed h.chains

theorem subseq (h : ObserverLimit E z Q D A q) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ObserverLimit (E ∘ φ) (z ∘ φ) (Q ∘ φ) (D ∘ φ) A q := by
  refine ⟨h.marks.subseq hφ, h.distance, h.chains, h.hol, ?_, h.unit, h.patch,
    fun K hk hd => (h.defect K hk hd).comp hφ.tendsto_atTop⟩
  intro u hu w hw
  obtain ⟨W, hW, ht⟩ := h.converges u hu w hw
  exact ⟨W, hW, hφ.tendsto_atTop.eventually ht⟩

/-- Evaluation is compatible with a moving point in the limiting complement. -/
theorem tendsto_comp (h : ObserverLimit E z Q D A q) {w : ℕ → ℂ} {a : ℂ}
    (ha : a ∉ A) (hw : Tendsto w atTop (𝓝 a)) :
    Tendsto (fun n => Q n (observerMap (E n) (z n) (w n)) / Q n (z n)) atTop (𝓝 (q a)) := by
  refine h.converges.tendsto_comp (h.hol.continuousOn a ha) ha ?_
  rwa [nhdsWithin_eq_nhds.mpr (h.marks.closed.isOpen_compl.mem_nhds ha)]

end ObserverLimit

theorem exists_observerLimit {E : ℕ → Set ℂ} {z : ℕ → ℂ} {δ : ℕ → ℝ}
    {Q : ℕ → ℂ → ℂ} {D : ℕ → ℂ → ℝ}
    (o : ∀ n, Observer (E n) (fun w => ‖Q n w‖) (D n) (δ n) (z n))
    (hQ : ∀ n, Integrable (fun w => ‖Q n w‖))
    (hol : ∀ n, DifferentiableOn ℂ (Q n) (E n)ᶜ)
    (hDi : ∀ n, Integrable (D n)) (hD : ∀ n w, 0 ≤ D n w)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hne : ∀ n, (E n).Nonempty) (hc : ∀ n, IsClosed (E n))
    (hs : UniformDustChains (fun n => observerMarks (E n) (z n))) :
    ∃ (φ : ℕ → ℕ) (A : Set ℂ) (q : ℂ → ℂ), StrictMono φ ∧
      ObserverLimit (E ∘ φ) (z ∘ φ) (Q ∘ φ) (D ∘ φ) A q := by
  obtain ⟨φ, hφ, A, ha, h0, hchain⟩ := exists_observerMarkLimit hne hc (fun n => (o n).away) hs
  obtain ⟨ψ, q, hψ, hq, ht, hq0, hpatch, hdef⟩ := observer_normal_subseq
    (E := E ∘ φ) (z := z ∘ φ) (δ := δ ∘ φ) (Q := Q ∘ φ) (D := D ∘ φ)
    (fun n => o (φ n)) (fun n => hQ (φ n)) (fun n => hol (φ n))
    (fun n => hDi (φ n)) (fun n => hD (φ n)) (hδ.comp hφ.tendsto_atTop) ha.closed
    (isConnected_compl_of_chains ha.closed hchain).isPreconnected ha.pointwise
  exact ⟨φ ∘ ψ, A, q, hφ.comp hψ, ha.subseq hψ, h0, hchain, hq, ht, hq0, hpatch, hdef⟩

namespace Phases

variable {c : ℂ} (P : Phases c)

/-- For the actual phase partitions, finite pole witnesses supply the
holomorphy and the phase geometry supplies all the needed chain bounds. -/
theorem observer_limit {N T : ℕ → ℕ} {L z : ℕ → ℂ} {δ : ℕ → ℝ}
    {Q : ℕ → ℂ → ℂ} {D : ℕ → ℂ → ℝ}
    (hw : ∀ n, Witness c (P.p (N n)) (L n) (Q n))
    (hi : ∀ n, Integrable (Q n)) (hD : ∀ n, IsPushDefect c (Q n) (T n) (D n))
    (o : ∀ n, Observer (marks c (P.p (N n))) (fun w => ‖Q n w‖) (D n) (δ n) (z n))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (A : Set ℂ) (q : ℂ → ℂ), StrictMono φ ∧
      ObserverLimit (fun n => marks c (P.p (N (φ n)))) (z ∘ φ) (Q ∘ φ) (D ∘ φ) A q := by
  exact exists_observerLimit (E := fun n => marks c (P.p (N n))) (Q := Q) o
    (fun n => (hi n).norm) (fun n => (hw n).differentiableOn_compl)
    (fun n => (hD n).integrable) (fun n => (hD n).nonneg) hδ
    (fun n => ⟨_, mem_range_self (⟨0, P.inv_period_pos (N n)⟩ : Fin (P.p (N n)))⟩)
    (fun _ => (finite_range _).isClosed) (P.observer_uniformDustChains (fun n => (o n).away))

/-- A sequence of normalized witnesses with vanishing terminal loss
gives one limiting differential and an error density on the same subsequence.
The observers retain their location and pole-avoidance bounds at every index. -/
theorem exists_push_observer_limit {N T : ℕ → ℕ} {L : ℕ → ℂ} {δ : ℕ → ℝ}
    {Q : ℕ → ℂ → ℂ}
    (hw : ∀ n, Witness c (P.p (N n)) (L n) (Q n))
    (hi : ∀ n, Integrable (Q n)) (hm : ∀ n, mass (Q n) = 1)
    (hδ : Tendsto δ atTop (𝓝 0)) (hp : ∀ n, 0 < δ n)
    (hloss : ∀ n, 1 - mass ((MLC.Quad.push c)^[T n] (Q n)) ≤ δ n) :
    ∃ (D : ℕ → ℂ → ℝ) (z : ℕ → ℂ) (φ : ℕ → ℕ) (A : Set ℂ) (q : ℂ → ℂ),
      (∀ n, IsPushDefect c (Q n) (T n) (D n) ∧
        Observer (marks c (P.p (N n))) (fun w => ‖Q n w‖) (D n) (δ n) (z n) ∧
        ‖z n‖ ≤ 32 * diam (P.X 0 0) ∧
        ∀ j < P.p (N n), P.δ / 64 * diam (P.X (N n) j) ≤ ‖z n - x c j‖) ∧
      StrictMono φ ∧
      ObserverLimit (fun n => marks c (P.p (N (φ n)))) (z ∘ φ) (Q ∘ φ) (D ∘ φ) A q := by
  choose D z hD ho hb hs using fun n =>
    P.exists_push_observer (N n) (hw n) (hi n) (hm n) (T n) (hp n) (hloss n)
  obtain ⟨φ, A, q, hφ, h⟩ := P.observer_limit hw hi hD ho hδ
  exact ⟨D, z, φ, A, q, fun n => ⟨hD n, ho n, hb n, hs n⟩, hφ, h⟩

end Phases

end MandelbrotArea.Kurik.Rate
