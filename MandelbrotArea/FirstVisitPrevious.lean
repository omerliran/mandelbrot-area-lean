module

public import MandelbrotArea.FirstVisitBasic

/-!
# Last contact before the first arrival on a lifted island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U T Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx} {s t : ℝ}

public theorem FirstOn.previous [Finite Idx] (f₀ : FirstOn E G J T s t)
    (l : LiftedLane E B x n U P G F J i Y) (p₀ : T ∈ B.lifted P) :
    ∃ r ∈ Ico (0:ℝ) t, E.rise G s r ∈ B.others P T ∧
      ∀ u ∈ Ioo r t, P (E.rise G s u) ∈ B.region := by
  have b := l.sub f₀.good
  have sub : Icc (0:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl f₀.time.2
  have c := (l.recovers.rise_cont b f₀.good).mono sub
  have e := (l.recovers.rise_into b f₀.good).mono_left sub
  have k := times_others l.layout (fun _ h => l.layout.alone p₀ h) c e
  have z := left_mem_Icc.mpr f₀.time.1.le
  have start : E.rise G s 0 ∈ B.others P T :=
    ⟨e z,Layout.lifted_exterior l.start.lifted (l.start.feet b),
      f₀.before 0 ⟨le_rfl,f₀.time.1⟩⟩
  obtain ⟨r,hr,last⟩ := k.exists_isGreatest ⟨0,z,start⟩
  have ne : r ≠ t := fun h => hr.2.2.2 (h.symm ▸ f₀.stop)
  refine ⟨r,⟨hr.1.1,lt_of_le_of_ne hr.1.2 ne⟩,hr.2,?_⟩
  intro u hu
  have a : u ∈ Ico (0:ℝ) t := ⟨hr.1.1.trans hu.1.le,hu.2⟩
  have w := Ico_subset_Icc_self a
  by_contra n₀
  exact hu.1.not_ge (last ⟨w,e w,n₀,f₀.before u a⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
