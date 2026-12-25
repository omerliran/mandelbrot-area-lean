module

public import MandelbrotArea.CollarGermMark
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching an arbitrary smaller patch to the specified return family
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Collar
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {J L : ι → Set ℂ}

/-- Identification at the original return. The inner patch may use a
different buffer and different principal choices. -/
public theorem first {F : ℂ → ℂ → ℂ}
    (o : IsOpen U) (v : IsOpen V) (k : IsCompact (closure U)) (j : closure U ⊆ V)
    (l : closure (source n U V a) ⊆ U)
    (q : ∀ᶠ c in 𝓝 a, ∃ H : ℂ ≃ₜ ℂ,
      Principal ((quad c)^[n]) (source n U V c) (g c) H)
    (m : ∀ᶠ c in 𝓝 a, c ∈ X ↔ (0:ℂ) ∈ little n U V c)
    (d : Buffer F 0 S) (u : IsOpen S)
    (y : filled (F 0) S = little n U V a)
    (e : ∀ x ∈ little n U V a, ∀ᶠ p : ℂ × ℂ in 𝓝 (0,x),
      F p.1 p.2 = (quad (a+p.1))^[n] p.2)
    (i : Marks F 0 S f) : Represents f M g X a := by
  let G := fun t ↦ (quad (a+t))^[n]
  have h : Tendsto (fun t ↦ a+t) (𝓝 (0:ℂ)) (𝓝 a) := by
    have u₁ : ContinuousAt (fun t ↦ a+t) (0:ℂ) := continuousAt_const.add continuousAt_id
    simpa only [add_zero] using u₁.tendsto
  have b : Buffer G 0 U := by
    apply buffer_cut k v j
    · intro x _
      have q₁ : ContinuousAt (fun p : ℂ × ℂ ↦ (a+p.1,p.2)) (0,x) :=
        (continuousAt_const.add continuousAt_fst).prodMk continuousAt_snd
      exact (Trail.return_analytic n _).continuousAt.comp q₁
    simpa only [G,source,add_zero] using l
  have p : Marks G 0 U (fun t ↦ g (a+t)) := by
    apply marks_cut (L:=fun _ ↦ V)
    filter_upwards [h.eventually q] with t r
    exact ⟨subset_closure.trans j,r⟩
  have z : filled (F 0) S = filled (G 0) U := by
    rw [y]
    simp only [G,add_zero,little,source,cut (subset_closure.trans j)]
  apply (same d b u o z (by rw [y];exact e) i p).represent
  filter_upwards [h.eventually q,h.eventually m] with t r a₀
  obtain ⟨_,r⟩ := r
  exact ⟨r.critical.trans a₀.symm,fun _ ↦ rfl⟩

end Collar
end
end MandelbrotArea.Periods.Parapuzzle
