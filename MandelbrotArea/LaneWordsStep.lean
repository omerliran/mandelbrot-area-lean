module

public import MandelbrotArea.LaneWordsBasic

/-!
# Recording a selected traversal or rejecting its departure
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {L : ℝ → ℂ} {J : Set ℝ} {i : Idx}
  {τ : C(I,ℂ)} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {l : Lane S × Bool} {θ : ℝ}

public theorem CappedRun.letter [Fintype Idx] (v : CappedRun S (P ∘ quad x)^[j] L J τ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x)
    (k : l ∈ S.selected θ) (t : Lane.carries l ((projectPath x P)^[j] τ)) :
    S.letter (P ∘ quad x)^[j] θ (τ 0) τ :=
  ⟨l, k, rfl, v.record t d c e⟩

public theorem CappedRun.letter_or_departure [Fintype Idx]
    (v : CappedRun S (P ∘ quad x)^[j] L J τ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x)
    (k : ¬ Peripheral ((P ∘ quad x)^[j] ⁻¹' S.marks) τ)
    (t : (P ∘ quad x)^[j] (τ 0) = S.chart i 0) (θ : ℝ) :
    S.letter (P ∘ quad x)^[j] θ (τ 0) τ ∨ S.departure i (S.selected θ) x P j (τ 0) τ :=
  or_iff_not_imp_left.mpr fun h =>
    ⟨rfl, t, k, fun _ sel carry => h (v.letter d c e sel carry)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
