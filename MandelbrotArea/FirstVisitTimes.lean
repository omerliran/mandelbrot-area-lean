module

public import MandelbrotArea.FirstVisitBasic

/-!
# Distinct first contact times of lifted components
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx}
  {s t : ℝ} {θ₁ : Set ℂ → ℝ}

public theorem LiftedLane.hit_times (d : LiftedLane E B x n U P G F J i Y)
    (j : s ∈ J) (p₀ : t ≤ 1) :
    ∃ θ₁, HitTimes E B P G s t θ₁ := by
  have sub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl p₀
  have c := (d.recovers.rise_cont (d.sub j) j).mono sub
  have g := (d.recovers.rise_into (d.sub j) j).mono_left sub
  have first : ∀ T ∈ E.met B P G s t, ∃ v ∈ Icc (0 : ℝ) t,
      E.rise G s v ∈ T ∧ ∀ u ∈ Ico 0 v, E.rise G s u ∉ T :=
    fun _ h => d.layout.first_time c g h.1 h.2
  choose! θ hθ using first
  exact ⟨θ, fun T h => (hθ T h).1, fun T h => (hθ T h).2.1, fun T h => (hθ T h).2.2⟩

public theorem HitTimes.inj (d : HitTimes E B P G s t θ₁)
    (q₀ : PuncturedLayout B U P) : InjOn θ₁ (E.met B P G s t) := by
  intro T hT Z hZ e
  by_contra ne
  have hit := d.hits T hT
  rw [e] at hit
  exact disjoint_left.mp (q₀.disjoint hT.1 hZ.1 ne) hit (d.hits Z hZ)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
