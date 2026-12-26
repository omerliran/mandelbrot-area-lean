module

public import MandelbrotArea.LowTipsLine

/-!
# Sliding the ends of a chord in two lifted collars
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ} {v w : C(I,ℂ)}

public theorem LowTips.slide (h : LowTips X Y r v) (k : LowTips X Y r w) (a : r ≤ 1) :
    ∃ F : I × I → ℂ, Continuous F ∧ (∀ u, F (0,u) = tipChord (v 0) (v 1) u) ∧
      (∀ u, F (1,u) = tipChord (w 0) (w 1) u) ∧
      (∀ u, F (u,0) ∈ X.lowBand r) ∧ (∀ u, F (u,1) ∈ Y.lowBand r) ∧
      ∀ q, F q ∈ disk := by
  obtain ⟨γ,γ0,γ1,l⟩ := X.low_path a h.left k.left
  obtain ⟨η,η0,η1,m⟩ := Y.low_path a h.right k.right
  refine ⟨fun q => tipLine (γ q.1) (η q.1) q.2,
    tipLine_cont (γ.continuous.comp continuous_fst) (η.continuous.comp continuous_fst)
      continuous_snd, ?_, ?_, ?_, ?_, fun q => tipLine_in (l q.1).1 (m q.1).1 q.2⟩
  · intro u
    change tipLine (γ 0) (η 0) u = tipLine (v 0) (v 1) u
    rw [γ0,η0]
  · intro u
    change tipLine (γ 1) (η 1) u = tipLine (w 0) (w 1) u
    rw [γ1,η1]
  · intro u
    change tipLine (γ u) (η u) 0 ∈ X.lowBand r
    rw [tipLine_zero]
    exact l u
  · intro u
    change tipLine (γ u) (η u) 1 ∈ Y.lowBand r
    rw [tipLine_one]
    exact m u

public theorem low_tips_exist (X Y : Side S) (p : 0 < r) : ∃ v, LowTips X Y r v := by
  obtain ⟨x,l⟩ := X.low_nonempty p
  obtain ⟨y,m⟩ := Y.low_nonempty p
  refine ⟨tipChord x y, ?_, ?_, tipLine_in l.1 m.1⟩
  · change tipLine x y 0 ∈ X.lowBand r
    rw [tipLine_zero]
    exact l
  · change tipLine x y 1 ∈ Y.lowBand r
    rw [tipLine_one]
    exact m

end MandelbrotArea.Periods.Renorm.Coverage.Surface
