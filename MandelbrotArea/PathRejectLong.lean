module

public import MandelbrotArea.PathRejectBasic

/-!
# A common test for disjoint departures from reachable marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m n j u k₀ N h₀ : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ s ω : ℝ}
  {α : ℕ → ℝ} {u₀ : ℕ → ℕ}

public theorem AtStage.frequent_test (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (p₀ : ∀ i < h₀, 0 < α i) (w₀ : ∀ i < h₀, ∀ l, B.width l ≤ (u₀ i:ℝ) * α i)
    (v : ∀ i, B.width i ≤ ω) (n₀ : ℕ) :
    ∃ V, StripCost V ((reachBound (2^N) u₀ h₀:ℝ) * (2:ℝ)^N * (((m+1:ℕ):ℝ) * ω)) ∧
      ∀ L, B.frequent (P ∘ quad x)^[j] α h₀ n₀ L → TestCount V L n₀ := by
  have size := Layout.reached_size apart d.cycle d.pos e b p₀ w₀
  let D (i : Fin (m+1)) := (size i).1.toFinset
  have bound (i) : (D i).card ≤ reachBound (2^N) u₀ h₀ :=
    (ncard_eq_toFinset_card _ (size i).1).symm.trans_le (size i).2
  obtain ⟨V,cost,test⟩ := h.all_departures d e z b apart bound v
  refine ⟨V,cost,?_⟩
  rintro L ⟨J,disjoint,runs⟩
  refine ⟨J,fun k => (runs k).choose_spec.1.2.1,disjoint,?_⟩
  intro k
  obtain ⟨τ,⟨run,_,np⟩,i,mem,label⟩ := runs k
  exact test i (τ 0) ((size i).1.mem_toFinset.mpr mem) L (J k) τ run
    ⟨rfl,label,np,fun _ h => h.elim⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
