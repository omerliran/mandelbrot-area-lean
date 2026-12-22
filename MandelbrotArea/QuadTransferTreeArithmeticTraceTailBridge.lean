module

public import MandelbrotArea.QuadTransferTreeFilterInverseDivergenceBridge
public import MandelbrotArea.TreeArithmeticConjugate
public import MandelbrotArea.TreeArithmeticDelete
public import MandelbrotArea.TraceLogarithm
public import MandelbrotArea.TraceRotations
public import MandelbrotArea.TraceTail

/-!
# Pass 105: Robust Residue-Class Divergence, Galois-Conjugate Escape, Trace Means & Perturbed Energy, High-Period Trace-Tail Nullity, and Determinant Logarithm Rotation Bounds

Bridges prebuilt `TreeArithmeticClasses`, `TreeArithmeticConjugate`, `TreeArithmeticDelete`,
`TraceDifference`, `TraceLogarithm`, `TraceMeans`, `TraceRotations`, and `TraceTail` onto
`Renorm.InfiniteReturns`:

1. `infiniteReturns_every_residue_class_diverges_robustly`: on `InfiniteReturns c`, every
   residue class `m < q` has a nonzero `treeMass i c ≠ 0`, and for every `Level c q U V`,
   `filteredMass q m c` diverges robustly after removing any finite set `S` (`tree_robust`) or
   all centers of duration `≤ b` (`high_centers`).
2. `infiniteReturns_tree_arithmetic_conjugate_and_escape`: packages `Arithmetic.conjugate`,
   `Arithmetic.escape_class`, and `Arithmetic.some_escape` (escaping Galois conjugate for
   integral algebraic `InfiniteReturns` parameters).
3. `infiniteReturns_trace_means_cauchy_and_perturbed_energy`: packages `TraceMeans.{recurrent,
   trace_means, cauchy_means, avoids, squared}` and `TraceDifference.perturbed` on
   `InfiniteReturns`.
4. `infiniteReturns_trace_tail_high_periods_and_null_failure`: packages
   `TraceTail.{remove_finite, high_periods, high_periods_ae}` and proves Lebesgue measure zero
   for the set of `InfiniteReturns` parameters where high-duration trace energy eventually
   drops below `θ * n`.
5. `infiniteReturns_trace_logarithm_and_rotation_invariance`: packages `TraceLogarithm.log_series`
   with `TraceRotations.{rotated_log, rotated_det}` on `InfiniteReturns`.
6. `infiniteReturns_tree_delete_finite_suppression_package`: packages
   `TreeArithmeticDelete.{weight_summable, conditional_weight, suppressed}`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferTreeArithmeticTraceTailBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Susceptibility

/-- **Robust non-vanishing and divergence of every residue class on `InfiniteReturns`:** -/
public theorem infiniteReturns_every_residue_class_diverges_robustly
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    (∀ {q m : ℕ}, m < q → ∃ i, i % q = m ∧ treeMass i c ≠ 0) ∧
    (∀ {q m : ℕ} {U V : Set ℂ}, Level c q U V → m < q →
      ¬ Summable (filteredMass q m c) ∧
      (∀ S : Finset ℂ, ¬ Summable (fun i => if i % q = m then
        ∑ a ∈ candidates i \ S, treeWeight i a / (c - a) else 0)) ∧
      (∀ b : ℕ, ¬ Summable (fun i => if i % q = m then
        ∑ a ∈ (candidates i).filter (fun z => b < duration z),
          treeWeight i a / (c - a) else 0))) :=
  ⟨fun hl => Arithmetic.every_class hinf hl,
   fun hv hl => ⟨every_class_diverges hinf hv hl,
     fun S => tree_robust hinf hv hl S,
     fun b => high_centers hinf hv hl b⟩⟩

/-- **Escaping Galois conjugate and zero-preserving `treeMass` transfer on `InfiniteReturns`:** -/
public theorem infiniteReturns_tree_arithmetic_conjugate_and_escape :
    (∀ {c : ℂ} {i : ℕ}, Renorm.InfiniteReturns c → treeMass i c = 0 →
      ∃ z : ℂ, z ∉ M ∧ ∀ n, treeMass n c = 0 ↔ treeMass n z = 0) ∧
    (∀ {z : ℂ} {q m : ℕ}, z ∉ M → m < q → ∃ i, i % q = m ∧ treeMass i z ≠ 0) ∧
    (∀ {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ),
      Renorm.InfiniteReturns (φ x) → IsIntegral ℤ (φ x) → ∃ ψ : K →+* ℂ, ψ x ∉ M) :=
  ⟨fun hinf hz => Arithmetic.conjugate hinf hz,
   fun hz hl => Arithmetic.escape_class hz hl,
   fun x φ hinf hint => Arithmetic.some_escape (x := x) φ hinf hint⟩

/-- **Recurrent inverse derivatives, trace means, Cauchy means, and perturbed energy on `InfiniteReturns`:** -/
public theorem infiniteReturns_trace_means_cauchy_and_perturbed_energy
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop, ε ≤ ‖(dyn c n)⁻¹‖ ^ 2) ∧
    (∀ n : ℕ, c ∉ candidates n) ∧
    (∀ {θ : ℝ}, 0 < θ → θ < 1 →
      (∃ᶠ n : ℕ in atTop, θ * n < ∑ j ∈ Finset.range n, ‖trace (j + 1) c‖ ^ 2) ∧
      (∃ᶠ n : ℕ in atTop, θ * n <
        ∑ j ∈ Finset.range n, ‖∑ a ∈ roots j, kernel j a (fun z => (c - z)⁻¹)‖ ^ 2) ∧
      (∀ {v : ℕ → ℂ}, Small v →
        ∃ᶠ n : ℕ in atTop, θ * n < ∑ j ∈ Finset.range n, ‖trace (j + 1) c - v j‖ ^ 2)) :=
  ⟨recurrent hinf, fun n => avoids hinf n,
   fun h0 h1 => ⟨trace_means hinf h0 h1, cauchy_means hinf h0 h1,
     fun hv => Susceptibility.perturbed hinf h0 h1 hv⟩⟩

/-- **High-period trace-tail energy and measure-zero elimination of its failure locus:** -/
public theorem infiniteReturns_trace_tail_high_periods_and_null_failure :
    (∀ {c : ℂ}, Renorm.InfiniteReturns c → Repelling c → ∀ (b : ℕ) {θ : ℝ}, 0 < θ → θ < 1 →
      (∀ S : Finset ↑centers, ∃ᶠ n : ℕ in atTop, θ * n <
        ∑ j ∈ Finset.range n, ‖∑ a ∈ roots j \ S, kernel j a (fun z => (c - z)⁻¹)‖ ^ 2) ∧
      (∃ᶠ n : ℕ in atTop, θ * n <
        ∑ j ∈ Finset.range n,
          ‖∑ a ∈ (roots j).filter (fun a : ↑centers => b < duration a),
            kernel j a (fun z => (c - z)⁻¹)‖ ^ 2)) ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ ∃ (b : ℕ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
      ∀ᶠ n : ℕ in atTop,
        ∑ j ∈ Finset.range n,
          ‖∑ a ∈ (roots j).filter (fun a : ↑centers => b < duration a),
            kernel j a (fun z => (c - z)⁻¹)‖ ^ 2 ≤ θ * n} = 0 := by
  refine ⟨fun {c} hinf hrep b {θ} h0 h1 =>
    ⟨fun S => remove_finite hinf hrep S h0 h1, high_periods hinf hrep b h0 h1⟩, ?_⟩
  have hae : ∀ᵐ c : ℂ ∂volume, ¬ (Renorm.InfiniteReturns c ∧ ∃ (b : ℕ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
      ∀ᶠ n : ℕ in atTop,
        ∑ j ∈ Finset.range n,
          ‖∑ a ∈ (roots j).filter (fun a : ↑centers => b < duration a),
            kernel j a (fun z => (c - z)⁻¹)‖ ^ 2 ≤ θ * n) := by
    filter_upwards [high_periods_ae] with c hc
    rintro ⟨hinf, b, θ, h0, h1, hev⟩
    have hfreq := hc hinf b θ h0 h1
    exact ((hfreq.and_eventually hev).exists).elim fun n ⟨hlt, hle⟩ => hlt.not_ge hle
  simpa only [not_not] using ae_iff.mp hae

/-- **Determinant logarithm power series and primitive-root rotation bounds on `InfiniteReturns`:** -/
public theorem infiniteReturns_trace_logarithm_and_rotation_invariance
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    AnalyticOnNhd ℂ (logarithm c) (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, determinant c z = Complex.exp (logarithm c z)) ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => z ^ n * (trace n c / n)) (logarithm c z)) ∧
    (∀ {q : ℕ} {U V : Set ℂ} {z t : ℂ}, Level c q U V → ‖z‖ < 1 → ‖t‖ = 1 → t ^ q = 1 →
      ‖logarithm c z - logarithm c (t * z)‖ ≤ 2 * ∑' n, rotationCost c q n ∧
      ‖determinant c z‖ ≤ Real.exp (2 * ∑' n, rotationCost c q n) * ‖determinant c (t * z)‖) := by
  obtain ⟨hana, hexp, hsum⟩ := log_series hinf
  exact ⟨hana, hexp, hsum, fun hv hz ht hq =>
    ⟨rotated_log hinf hv hz ht hq, rotated_det hinf hv hz ht hq⟩⟩

/-- **Summability of individual center weights and finite-set residue suppression:** -/
public theorem infiniteReturns_tree_delete_finite_suppression_package :
    (∀ x : ↑centers, Summable (fun i => treeWeight i x.val)) ∧
    (∀ (c : ℂ) (S : Finset ℂ) (q m : ℕ),
      Summable (fun i => if i % q = m then
        ∑ a ∈ S ∩ candidates i, treeWeight i a / (c - a) else 0)) :=
  ⟨fun x => weight_summable x, fun c S q m => suppressed c S q m⟩

end
end MandelbrotArea.Periods.QuadTransferTreeArithmeticTraceTailBridge
