module

public import MandelbrotArea.HoleLayoutBasic

/-!
# Physical ports from separated enlarged disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {D : Holes Idx} {r : ℝ} {i j : Idx}

public theorem Holes.Room.port (h : D.Room r) (i : Idx) :
    Port D.exterior (D.chart i) r (Real.log r / (2*π)) := by
  have p := mul_pos zero_lt_two Real.pi_pos
  have cutoff : Real.exp (2 * π * (Real.log r / (2*π))) = r := by
    rw [mul_div_cancel₀ _ p.ne',Real.exp_log (zero_lt_one.trans h.large)]
  have sub : ball (0:ℂ) r ⊆ ball 0 (D.radius i) := ball_subset_ball (h.small i).le
  have inj := (D.inj i).mono sub
  refine ⟨div_pos (Real.log_pos h.large) p,cutoff.le,(D.analytic i).mono sub,inj,?_,?_⟩
  · intro z m e
    exact e (mem_iUnion.mpr ⟨i,z,mem_closedBall_zero_iff.mpr m,rfl⟩)
  · intro z m n e
    rw [cutoff] at n
    have a : z ∈ ball 0 r := mem_ball_zero_iff.mpr n
    obtain ⟨j,b⟩ := mem_iUnion.mp e
    by_cases d : i = j
    · subst j
      obtain ⟨w,k,l⟩ := b
      have eq := inj (closedBall_subset_ball h.large k) a l
      exact m.not_ge (eq ▸ mem_closedBall_zero_iff.mp k)
    exact disjoint_left.mp (h.separate d) ⟨z,a,rfl⟩ (D.contained _ h.large b)

public theorem Holes.Room.disjoint (h : D.Room r) (d : i ≠ j) :
    Disjoint ((D.chart i ∘ wind) '' band (Real.log r / (2*π)))
      ((D.chart j ∘ wind) '' band (Real.log r / (2*π))) := by
  have sub (k : Idx) : (D.chart k ∘ wind) '' band (Real.log r / (2*π)) ⊆ D.enlarged k r := by
    rintro _ ⟨z,a,rfl⟩
    exact ⟨wind z,(h.port k).wind_mem a,rfl⟩
  exact (h.separate d).mono (sub i) (sub j)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
