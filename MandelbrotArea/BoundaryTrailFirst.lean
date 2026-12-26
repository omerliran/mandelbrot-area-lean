module

public import MandelbrotArea.BoundaryTrailBasic
import MandelbrotArea.BoundaryTrailCuts

/-!
# First exit and the marks excluded by the terminal cut
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {E V Y Y' : Set ℂ} {x : ℂ} {ψ : ℂ → ℂ}

public lemma first_out (h : Exits m n J x ψ) (s : Y ⊆ ψ '' disk) :
    ∃ d, FirstOut m x Y d := by
  obtain ⟨t,_,out⟩ := h
  have u : ∃ i, (mark m i).eval x ∉ Y := ⟨n+t,fun z ↦ out (s z)⟩
  exact ⟨Nat.find u,fun _ p ↦ not_not.mp (Nat.find_min u p),Nat.find_spec u⟩

public lemma FirstOut.depth (h : FirstOut m x Y d) (p : ∀ j < l, (mark m j).eval x ∈ Y) :
    l ≤ d :=
  le_of_not_gt (fun lt ↦ h.out (p d lt))

public lemma FirstOut.ends (h : FirstOut m x Y d) (v : dyn x m ≠ 0) (p : 2 ≤ d) :
    0 ∈ terminal m x Y d ∧ (mark m 1).eval x ∈ terminal m x Y d := by
  have both (j : ℕ) (u : j ≤ 1) : (mark m j).eval x ∈ terminal m x Y d :=
    (cut_mark v).mpr (fun _ l ↦ h.before _ (by omega))
  exact ⟨by simpa only [mark_zero,eval_zero] using both 0 zero_le_one,both 1 le_rfl⟩

/-- A later mark in the terminal cut would either reach the first failure
or remain in the source through the prescribed exit. -/
public lemma FirstOut.miss (h : FirstOut m x Y d) (v : dyn x m ≠ 0)
    (e : Exits m n J x ψ) (s : Y ⊆ ψ '' disk)
    (l : n+J+2 ≤ d+d) (p : 2 ≤ j) (q : j ≤ n) :
    (mark m j).eval x ∉ terminal m x Y d := by
  intro t
  have u := (cut_mark v).mp t
  by_cases b : j ≤ d
  · have a := u (d-j) (by omega)
    rw [Nat.add_sub_of_le b] at a
    exact h.out a
  obtain ⟨k,hk,out⟩ := e
  have a := u (n+k-j) (by omega)
  rw [Nat.add_sub_of_le (show j ≤ n+k by omega)] at a
  exact out (s a)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
