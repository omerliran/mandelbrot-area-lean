module

public import MandelbrotArea.BaseDiagonalBasic
import MandelbrotArea.MarkedJoinSkipsBasic
import MandelbrotArea.RayStripFamily

/-!
# Trimming a moving representative

After the cut, trace the moving endpoint backwards to its original
position. This holds both endpoints fixed while preserving avoidance
of the marks, and gives the two required representatives at times
zero and one.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M U S : Set ℂ} {a : ℂ} {v : I}

public theorem front_dual (H : I × I → ℂ) (h : Continuous H)
    (i : ∀ s, H (s,0) = a)
    (k : ∀ s t, t ≠ 0 → t ≠ 1 → H (s,t) ∉ M)
    (f : ∀ t, t ≠ 0 → t ≠ 1 → H (0,t) ∈ U)
    (y : ∀ t, t ≠ 0 → t ≠ 1 → H (1,t) ∉ S)
    (p : v ≠ 0) (q : v ≠ 1) (j : ∀ s, H (s,v) ∉ S) :
    DualArc M U S a (H (0,v)) := by
  let A : C(I × I,ℂ) := ⟨fun z => H (z.1,v*z.2),
    h.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))⟩
  let B : C(I × I,ℂ) := ⟨fun z => H (z.1 * unitInterval.symm z.2,v),
    h.comp ((continuous_fst.mul (unitInterval.continuous_symm.comp continuous_snd)).prodMk
      continuous_const)⟩
  have join (s : I) : A.curry s 1 = B.curry s 0 := by
    change H (s,v*1) = H (s * unitInterval.symm 0,v)
    simp
  obtain ⟨E,e⟩ := splice_family A.curry B.curry join
  have left (s : I) : E s 0 = a := by
    rw [e,splice_zero]
    change H (s,v*0) = a
    rw [mul_zero,i]
  have right (s : I) : E s 1 = H (0,v) := by
    rw [e,splice_one]
    change H (s * unitInterval.symm 1,v) = _
    simp
  have avoid (D : Set ℂ) (s : I)
      (cut : ∀ t, t ≠ 0 → t ≠ 1 → H (s,t) ∉ D)
      (track : ∀ t, H (s * unitInterval.symm t,v) ∉ D) :
      ∀ t, t ≠ 0 → t ≠ 1 → E s t ∉ D := by
    rw [e]
    refine splice_avoids ?_ (fun t _ _ => track t) (join s) ?_
    · intro t u _
      exact cut _ (frontCut_inner p q u).1 (frontCut_inner p q u).2
    rw [join]
    exact track 0
  refine ⟨E 0,left 0,right 0,?_,E 1,?_,avoid S 1 y (fun _ => j _)⟩
  · have first := avoid Uᶜ 0 (fun t u l => not_not.mpr (f t u l))
      (fun t => by rw [zero_mul]; exact not_not.mpr (f v p q))
    exact fun t u l => not_not.mp (first t u l)
  exact ⟨⟨E,rfl,rfl⟩,fun s => ⟨(left s).trans (left 0).symm,
    (right s).trans (right 0).symm,avoid M s (k s) (fun _ => k _ v p q)⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
