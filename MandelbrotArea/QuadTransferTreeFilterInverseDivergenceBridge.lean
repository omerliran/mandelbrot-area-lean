module

public import MandelbrotArea.QuadTransferTerminalThetaWeightedVisitsBridge
public import MandelbrotArea.TreeFilterCount
public import MandelbrotArea.TreeInverseDivergence
public import MandelbrotArea.TreeInverseTaylor

/-!
# Pass 104: Susceptibility Filtered-Coverage Nullity, Center Exposure, Determinant Annihilator, Residue-Class Divergence, and Taylor Series Evaluation

Bridges prebuilt `TreeFilterCount`, `TreeFilterScore`, `TreeInverseAnnihilator`,
`TreeInverseDivergence`, `TreeInverseProjection`, and `TreeInverseTaylor` onto
`Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_filtered_coverage_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting linear-budget filtered passes (`∃ K > 0, ∀ᶠ N, ∃ R, Susceptibility.Passes c N R (K * N)`).
2. `coreExceptional_filtered_passes_obstruction`: every `c ∈ coreExceptional` with
   `InfiniteReturns c` fails linear-budget filtered passes for every `K > 0`
   (`∃ᶠ N in atTop, ∀ R, ¬ Susceptibility.Passes c N R (K * N)`), packaged with `Passes.components` and
   `expose_center`.
3. `infiniteReturns_tree_inverse_annihilator_and_summable_vanishing`: packages
   `Susceptibility.annihilator` and `Susceptibility.summable_vanishes` on `InfiniteReturns`.
4. `infiniteReturns_tree_inverse_residue_divergence`: packages
   `Susceptibility.{projection_rigidity, class_divergence, multiples_diverge, mass_one}` on
   `InfiniteReturns`.
5. `infiniteReturns_tree_inverse_mass_and_projection_eval`: packages
   `Susceptibility.{mass_eval, rotated_small, projection_eval}` on `InfiniteReturns`.
6. `infiniteReturns_tree_inverse_taylor_origin_package`: packages
   `Susceptibility.{origin_determinant, origin_regular, origin_mass}` on `InfiniteReturns`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferTreeFilterInverseDivergenceBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Susceptibility

/-- **Zero-area elimination of linear-budget `Passes` parameters inside `InfiniteReturns`:** -/
public theorem infiniteReturns_filtered_coverage_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ R : ℕ, Susceptibility.Passes c N R (K * N)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, K, hK, hpass⟩
  exact ⟨hinf, filtered_coverage hinf hK hpass⟩

/-- **Pointwise filtered-passes obstruction on `coreExceptional`, component counting, and center exposure:** -/
public theorem coreExceptional_filtered_passes_obstruction
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (∀ K : ℝ, 0 < K → ∃ᶠ N : ℕ in atTop, ∀ R : ℕ, ¬ Susceptibility.Passes c N R (K * N)) ∧
    (∀ {N R : ℕ} {B : ℝ}, Susceptibility.Passes c N R B →
      ∃ T : Finset ↑components, T.card = N ∧
        ∀ U ∈ T, (dist c (central U).val) ^ 2 * Real.pi ≤ B * volume.real U.val) ∧
    (∀ {n : ℕ} {T : Finset ℂ} {B : ℝ}, T.card ≤ n → c ∉ T →
      expense c T (n + 1) < ‖treeMass (n + 1) c‖ * Real.sqrt B →
      ∃ x : ↑centers, x.val ∈ candidates (n + 1) ∧ x.val ∉ T ∧
        Periods.score c (componentOf x) < B) := by
  have hna : ¬ Ample c := hc.2.2.2.2.2.2
  refine ⟨fun K hK => ?_, fun hv => hv.components hinf, fun hd hu hb => expose_center hinf hd hu hb⟩
  by_contra h
  rw [Filter.not_frequently] at h
  apply hna (filtered_coverage hinf hK ?_)
  exact h.mono fun N hN => by
    push Not at hN
    exact hN

/-- **Determinant annihilator and summable-series vanishing on `InfiniteReturns`:** -/
public theorem infiniteReturns_tree_inverse_annihilator_and_summable_vanishing
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    (∀ {f : ℂ → ℂ} {B : ℝ}, AnalyticOnNhd ℂ f (ball 0 1) →
      ContinuousOn f (closedBall 0 1) →
      (∀ z : ℂ, ‖z‖ < 1 → ‖determinant c z‖ * ‖f z‖ ≤ B) →
      EqOn f (fun _ => 0) (closedBall 0 1)) ∧
    (∀ {b : ℕ → ℂ} {B : ℝ}, Summable b →
      (∀ z : ℂ, ‖z‖ < 1 → ‖determinant c z‖ * ‖analyticSum b z‖ ≤ B) →
      ∀ i, b i = 0) :=
  ⟨fun hv hh hp => annihilator hinf hv hh hp,
   fun hu hp => summable_vanishes hinf hu hp⟩

/-- **Residue-class divergence, projection rigidity, and `treeMass 1` on `InfiniteReturns`:** -/
public theorem infiniteReturns_tree_inverse_residue_divergence
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    treeMass 1 c = -(2 * c)⁻¹ ∧
    (∀ {q : ℕ} {U V : Set ℂ}, Level c q U V →
      ¬ Summable (filteredMass q 0 c) ∧
      (∀ {m : ℕ}, m < q → Summable (filteredMass q m c) →
        ∀ i, i % q = m → treeMass i c = 0) ∧
      (∀ {i : ℕ}, treeMass i c ≠ 0 → ¬ Summable (filteredMass q (i % q) c))) :=
  ⟨mass_one hinf, fun hv =>
    ⟨multiples_diverge hinf hv,
     fun hl hy => projection_rigidity hinf hv hl hy,
     fun hi => class_divergence hinf hv hi⟩⟩

/-- **Tree-mass and primitive-root residue-projection power-series evaluation on `InfiniteReturns`:** -/
public theorem infiniteReturns_tree_inverse_mass_and_projection_eval
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    (∀ {z : ℂ}, ‖z‖ < 1 →
      HasSum (fun i : ℕ => z ^ i * treeMass i c) (determinant c z)⁻¹) ∧
    (∀ {t z : ℂ} {q m : ℕ}, IsPrimitiveRoot t q → m < q → ‖z‖ < 1 →
      HasSum (fun i : ℕ => z ^ i * ((q : ℂ) * filteredMass q m c i)) (projection c t q m z)) ∧
    (∀ {q m : ℕ} {U V : Set ℂ} {t z : ℂ}, Level c q U V →
      ‖z‖ < 1 → ‖t‖ = 1 → t ^ q = 1 →
      ‖determinant c z‖ * ‖projection c t q m z‖ ≤
        q * Real.exp (2 * ∑' n, rotationCost c q n)) :=
  ⟨fun hz => mass_eval hinf hz,
   fun hp hl hz => projection_eval hinf hp hl hz,
   fun hv hz ht hq => rotated_small hinf hv hz ht hq _⟩

/-- **Determinant Taylor series at the origin and inverse-determinant `treeMass` coefficients:** -/
public theorem infiniteReturns_tree_inverse_taylor_origin_package
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    atOrigin (determinant c) = series c ∧
    (∀ i : ℕ, MandelbrotArea.coeff (fun t => (determinant c t)⁻¹) i = treeMass i c) ∧
    (∀ x : ↑centers, atOrigin (determinant x.val) = series x.val) :=
  ⟨origin_regular hinf, fun i => origin_mass hinf i, fun x => origin_determinant x⟩

end
end MandelbrotArea.Periods.QuadTransferTreeFilterInverseDivergenceBridge
