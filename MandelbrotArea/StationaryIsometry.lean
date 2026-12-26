module

public import MandelbrotArea.StationaryTravel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Limiting isometries at bounded images
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus
variable {ι : Type} {A : ι → Focus} {l : Filter ι} {U : Ultrafilter ι}
  {k : ι → ℕ} {x : ι → ℂ} {z a b : ℂ}

/-- At a bounded image of the origin, the complementary portion of
the cycle is again an expansion up to a term tending to zero. -/
public theorem Track.unit [l.NeBot] (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1))
    (t : Track A l k a b) : ‖b‖ = 1 := by
  let j := fun i ↦ (A i).p - k i
  have hj : ∀ᶠ i in l, j i ≤ (A i).p := Eventually.of_forall fun _ ↦ Nat.sub_le _ _
  have h := (approach mu hj t.start).2.norm.mul t.slope.norm
  rw [norm_one,one_mul] at h
  refine le_antisymm (le_of_tendsto_of_tendsto h mu ?_)
    (ge_of_tendsto t.slope.norm (t.lt.mono fun i hi ↦ (A i).d_lower hi.le))
  filter_upwards [t.lt] with i hi
  let S := A i
  have q : S.μ = deriv (S.G (j i)) (S.G (k i) 0) * S.d (k i) := by
    have r := S.chain hi.le 0
    rw [Hret,S.G_deriv,S.d_last,S.G_deriv] at r
    exact r
  change _ ≤ ‖S.μ‖
  rw [q,norm_mul,norm_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_self (norm_nonneg _) (S.d_lower (Nat.sub_le _ _))) (norm_nonneg _)

/-- A bounded input returning to a bounded set determines a limiting
affine isometry along the given ultrafilter. -/
public theorem returning (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (hk : ∀ᶠ i in (U : Filter ι), k i < (A i).p)
    {R : ℝ} (hit : ∀ᶠ i in (U : Filter ι),
      ∃ x : ℂ, ‖x‖ ≤ R ∧ ‖(A i).G (k i) x‖ ≤ R) :
    ∃ a b : ℂ, Track A (U : Filter ι) k a b := by
  have both : ∀ᶠ i in (U : Filter ι), ‖(A i).d (k i)‖ ≤ 16 ∧
      ‖(A i).G (k i) 0‖ ≤ R + 16*(R+1) := by
    filter_upwards [hit,hk,contact mu R] with i t h c
    obtain ⟨x,lo,hi⟩ := t
    exact c _ h.le _ lo hi
  obtain ⟨a,_,ta⟩ := take_limit (x := fun i ↦ (A i).G (k i) 0)
    (isCompact_closedBall 0 (R+16*(R+1))) (both.mono fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)
  obtain ⟨b,_,tb⟩ := take_limit (x := fun i ↦ (A i).d (k i))
    (isCompact_closedBall 0 16) (both.mono fun _ h ↦ mem_closedBall_zero_iff.mpr h.1)
  exact ⟨a,b,hk,ta,tb⟩

public theorem Track.reverse
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (t : Track A (U : Filter ι) k a b) (ne : a ≠ 0) :
    ∃ j c d, Track A (U : Filter ι) j c d ∧ c+d*a = 0 := by
  let j := fun i ↦ (A i).p - k i
  have pos : ∀ᶠ i in (U : Filter ι), 0 < k i := by
    have l := t.start.eventually (isOpen_ne.mem_nhds ne)
    filter_upwards [l] with i h
    apply Nat.pos_of_ne_zero
    intro e
    apply h
    rw [e,G,Y,comp_apply,comp_apply,iterate_zero_apply,back_psi]
  have lt : ∀ᶠ i in (U : Filter ι), j i < (A i).p :=
    (t.lt.and pos).mono fun i h ↦ Nat.sub_lt (A i).pos h.2
  have back : ∀ᶠ i in (U : Filter ι), (A i).G (j i) ((A i).G (k i) 0) = 0 := by
    filter_upwards [t.lt] with i h
    rw [← comp_apply (f := (A i).G (j i)),← (A i).G_mul,show j i + k i = (A i).p
      from Nat.sub_add_cancel h.le]
    exact (A i).G_last
  obtain ⟨c,d,r⟩ := returning mu lt (R := ‖a‖+1) (by
    filter_upwards [back,bound_lim t.start] with i h b
    exact ⟨_,b,by rw [h,norm_zero]; positivity⟩)
  exact ⟨j,c,d,r,tendsto_nhds_unique (r.travel mu t.start).1
    (tendsto_const_nhds.congr' (back.mono fun _ h ↦ h.symm))⟩

end Focus

end
end MandelbrotArea.Periods.Stationary
