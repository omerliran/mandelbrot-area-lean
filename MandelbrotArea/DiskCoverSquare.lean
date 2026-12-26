module

public import MandelbrotArea.DiskCoverBasic

/-!
# Lifting a branch through the normalized square map

Move the omitted critical value to zero and take an analytic square
root on the test domain. Its sign at the prescribed point selects
the desired lift.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {V : Set ℂ} {c x y : ℂ} {h : ℂ → ℂ}

public theorem twin.lift (u : c ∈ disk) (o : IsOpen V) (s : IsSimplyConnected V)
    (d : AnalyticOnNhd ℂ h V) (k : MapsTo h V disk) (e : ∀ z ∈ V, h z ≠ c^2)
    (l : x ∈ disk) (a : y ∈ V) (v : h y = twin c x) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ MapsTo g V disk ∧
       (∀ z ∈ V, twin c (g z) = h z) ∧ g y = x := by
  have b := mem_ball_zero_iff.mp u
  have b₂ := mem_ball_zero_iff.mp (disk_square u)
  have ma {w : ℂ} (p : ‖w‖ < 1) : AnalyticOnNhd ℂ (mobius w) disk :=
    fun _ t => (contDiffAt_mobius (n := ⊤) p (mem_ball_zero_iff.mp t)).analyticAt
  have d' : AnalyticOnNhd ℂ (mobius (c^2) ∘ h) V := (ma b₂).comp d k
  have free : 0 ∉ (mobius (c^2) ∘ h) '' V := by
    rintro ⟨z,t,j⟩
    exact e z t ((mobius_eq_zero_iff b₂ (mem_ball_zero_iff.mp (k t))).mp j).symm
  obtain ⟨r,ar,sq⟩ := Extremal.root o s d' free
  have init : r y ^ 2 = mobius c x ^ 2 := by
    rw [sq,comp_apply]
    apply injOn_mobius b₂ (mapsTo_mobius b₂ (k a)) (disk_square (mapsTo_mobius b l))
    rw [mobius_mobius b₂ (mem_ball_zero_iff.mp (k a))]
    exact v
  have chosen : ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ g y = mobius c x ∧
      ∀ z, g z ^ 2 = mobius (c^2) (h z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp init with j | j
    · exact ⟨r,ar,j,sq⟩
    exact ⟨-r,ar.neg,by rw [Pi.neg_apply,j,neg_neg],
      fun z => by rw [Pi.neg_apply,neg_sq]; exact sq z⟩
  obtain ⟨g,ag,gy,q⟩ := chosen
  have m : MapsTo g V disk := by
    intro z t
    apply disk_unsquare
    rw [q]
    exact mapsTo_mobius b₂ (k t)
  refine ⟨mobius c ∘ g,(ma b).comp ag m,(mapsTo_mobius b).comp m,?_,?_⟩
  · intro z t
    rw [twin,comp_apply,mobius_mobius b (mem_ball_zero_iff.mp (m t)),q,
      mobius_mobius b₂ (mem_ball_zero_iff.mp (k t))]
  rw [comp_apply,gy,mobius_mobius b (mem_ball_zero_iff.mp l)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
