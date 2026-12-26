module

public import MandelbrotArea.DiskPairBasic
import MandelbrotArea.ClosedChartRoom

/-!
# An analytic inverse disk away from the critical value
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x b : ℂ} {Y : Set ℂ} {P : ℂ ≃ₜ ℂ}

/-- A square root on an enlarged chart gives one univalent preimage.
Its closed image is disjoint from the image of the opposite branch. -/
public theorem PointedChart.unramified (u : PointedChart Y b) (e : x ∉ Y)
    (h : P ⁻¹' Y = Y) (t : P b = b) :
    ∃ K a, DiskPair x P Y b K a := by
  obtain ⟨C,d,c⟩ := u
  obtain ⟨r,l,a,i,m⟩ := d.grow (isClosed_singleton (X := ℂ) (x := x)).isOpen_compl
    (subset_compl_singleton_iff.mpr e)
  have reg : AnalyticOnNhd ℂ (fun z => C z - x) (ball 0 r) :=
    fun z p => (a z p).sub analyticAt_const
  obtain ⟨R,v,_,sq⟩ := reg.exists_root (fun _ p => sub_ne_zero.mpr (m p))
    (by decide : 2 ≠ 0)
  have f (z : ℂ) (p : z ∈ ball 0 r) : quad x (R z) = C z := by
    rw [quad,← sq z p,sub_add_cancel]
  have nz (z : ℂ) (p : z ∈ ball 0 r) : R z ≠ 0 := by
    intro j
    exact m p (show C z = x by rw [← f z p,j]; simp [quad])
  have center : (0:ℂ) ∈ ball 0 r := mem_ball_self (zero_lt_one.trans l)
  refine ⟨R '' closedBall 0 1,R 0,⟨R,⟨⟨r,l,v,?_⟩,rfl⟩,rfl⟩,?_,?_,h,
    fun j => (nz 0 center j).elim,?_⟩
  · intro y p z q j
    exact i p q ((f y p).symm.trans (by rw [j,f z q]))
  · rw [comp_apply,f 0 center,c,t]
  · rw [← image_comp,← d.image]
    exact Set.image_congr (fun z p => f z (closedBall_subset_ball l p))
  · intro _
    apply disjoint_left.mpr
    rintro _ ⟨y,p,rfl⟩ ⟨z,q,j⟩
    have py := closedBall_subset_ball l p
    have qz := closedBall_subset_ball l q
    have eq := i qz py ((f z qz).symm.trans (by rw [j,quad_even,f y py]))
    subst z
    exact nz y py (neg_eq_self.mp j.symm)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
