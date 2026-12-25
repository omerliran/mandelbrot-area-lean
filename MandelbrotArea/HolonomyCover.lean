module

public import MandelbrotArea.HolonomyTransport
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Disjoint marked disks and the area of the image cover
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ} {ι : Type}

/-- Choose a second label at least halfway out in the enlarged ball.
Choosing the center is allowed when it is the only label. -/
private lemma endpoint (m : x ∈ E) (p : 0 < r) :
    ∃ y ∈ E, dist x y ≤ 4*r ∧ ∀ z ∈ E, z ∈ ball x (4*r) → dist x z ≤ 8*dist x y := by
  let S := (dist x) '' (E ∩ ball x (4*r))
  have t : (0:ℝ) ∈ S := ⟨x,⟨m,mem_ball_self (by positivity)⟩,dist_self x⟩
  have b : BddAbove S := by
    refine ⟨4*r,?_⟩
    rintro _ ⟨y,⟨_,e⟩,rfl⟩
    exact (dist_comm _ _).trans_le (mem_ball.mp e).le
  have v : ∃ y ∈ E ∩ ball x (4*r), sSup S ≤ 2*dist x y := by
    rcases (le_csSup b t).eq_or_lt with l|l
    · exact ⟨x,⟨m,mem_ball_self (by positivity)⟩,by rw [dist_self,← l];norm_num⟩
    obtain ⟨a,⟨y,j,rfl⟩,h⟩ := exists_lt_of_lt_csSup ⟨_,t⟩ (half_lt_self l)
    exact ⟨y,j,by linarith⟩
  obtain ⟨y,⟨n,h⟩,k⟩ := v
  refine ⟨y,n,(dist_comm _ _).trans_le (mem_ball.mp h).le,fun z e d ↦ ?_⟩
  have h₀ : dist x z ≤ sSup S := le_csSup b ⟨z,⟨e,d⟩,rfl⟩
  linarith [dist_nonneg (x:=x) (y:=y)]

/-- A countable disjoint family in an arbitrary open neighborhood of
the source. Each fourfold enlargement is marked by one chord which
controls all labels in that enlargement. -/
private lemma marked_cover (o : IsOpen U) (t : E ⊆ U) :
    ∃ I : Set (ℂ × ℝ), I.Countable ∧
    ∃ (x y : I → ℂ) (r : I → ℝ), (∀ i, x i ∈ E) ∧ (∀ i, y i ∈ E) ∧
      (∀ i, dist (x i) (y i) ≤ 4*r i) ∧ (∀ i, 0 ≤ r i) ∧
      (∀ i j, i ≠ j → r i + r j ≤ dist (x i) (x j)) ∧
      (∀ i, ball (x i) (r i) ⊆ U) ∧ (∀ z ∈ E, ∃ i, dist (x i) z ≤ 8*dist (x i) (y i)) := by
  let T := {a : ℂ × ℝ | a.1 ∈ E ∧ 0 < a.2 ∧ a.2 ≤ 1 ∧ ball a.1 a.2 ⊆ U}
  obtain ⟨I,m,j,k⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    T Prod.fst Prod.snd 1 (fun _ h ↦ h.2.2.1) 4 (by norm_num)
  have h := j.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun _ h ↦ ⟨_,mem_ball_self (m h).2.1⟩)
  let x := fun i : I ↦ i.val.1
  let r := fun i : I ↦ i.val.2
  have p (i : I) : x i ∈ E := (m i.property).1
  have b (i : I) : 0 < r i := (m i.property).2.1
  choose y v d l using fun i ↦ endpoint (p i) (b i)
  refine ⟨I,h,x,y,r,p,v,d,fun i ↦ (b i).le,?_,fun i ↦ (m i.property).2.2.2,?_⟩
  · intro i a n
    exact (disjoint_ball_ball_iff (b i) (b a)).mp
      (j i.property a.property (fun eq ↦ n (Subtype.ext eq)))
  intro z e
  obtain ⟨δ,g,w⟩ := Metric.isOpen_iff.mp o z (t e)
  have r₀ : 0 < min δ 1 := lt_min g one_pos
  obtain ⟨a,i,y₀⟩ := k (z,min δ 1)
    ⟨e,r₀,min_le_right _ _,(ball_subset_ball (min_le_left _ _)).trans w⟩
  exact ⟨⟨a,i⟩,l ⟨a,i⟩ z e (y₀ (mem_ball_self r₀))⟩

private lemma cover_volume [Countable ι] (u : ι → ℂ) (r : ι → ℝ) (p : ∀ i, 0 ≤ r i)
    (m : ∀ s : Finset ι, ∑ i ∈ s, (r i)^2 * π ≤ ε) :
    volume (⋃ i, closedBall (u i) (r i)) ≤ ENNReal.ofReal ε := by
  apply (measure_iUnion_le _).trans
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  apply le_trans _ (ENNReal.ofReal_le_ofReal (m s))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.volume_closedBall,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (p i)]
  rw [← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]

/-- A bounded holomorphic motion defined on an arbitrary subset of the
plane takes null sets to null sets on the smaller parameter disk.
Neither measurability of the label set nor a motion of the whole
sphere is required. -/
public theorem BoundedHolomorphicMotion.null_inner
    (d : BoundedHolomorphicMotion c R X B h)
    (v : a ∈ closedBall c (R/4)) (m : E ⊆ X) (u : volume E = 0) :
    volume (h a '' E) = 0 := by
  refine le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε e _
  rw [zero_add,← ENNReal.ofReal_coe_nnreal]
  have p : 0 < (ε:ℝ) := e
  have k := ratioCost_pos
  let L := (2*ratioCost)^2*(2*B)^2
  let A := ratioCost^2 * π * (2*(L+1)+1) / (ε:ℝ)
  let δ := π / (16*Real.exp A)
  have A₀ : 0 < A := by unfold A L; positivity
  have δ₀ : 0 < δ := by unfold δ; positivity
  obtain ⟨U,t,o,l⟩ := E.exists_isOpen_lt_of_lt _ (show volume E < ENNReal.ofReal δ by
    rw [u]; exact ENNReal.ofReal_pos.mpr δ₀)
  have w := (l.trans_le le_top).ne
  have c₀ : volume.real U < δ := (ENNReal.lt_ofReal_iff_toReal_lt w).mp l
  have c₁ : Real.exp A * (16 * (volume.real U / π)) ≤ 1 := by
    have v₀ := (lt_div_iff₀ (by positivity : 0 < 16*Real.exp A)).mp c₀
    field_simp
    linarith
  obtain ⟨I,j,x,y,r,g,n,b,q,f,S,C⟩ := marked_cover o t
  have : Countable I := j.to_subtype
  let D := fun i ↦ ‖h a (x i)-h a (y i)‖
  have Y : h a '' E ⊆ ⋃ i, closedBall (h a (x i)) (ratioCost*D i) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,r₀⟩ := C z hz
    have v₀ := closedBall_subset_closedBall (by linarith [d.R_pos] : R/4 ≤ R/2) v
    have M := d.toHolomorphicMotion.ratio (m (g i)) (m hz) (m (n i)) r₀ v₀
    rw [dist_comm,dist_eq_norm (h a (x i)) (h a (y i))] at M
    exact mem_iUnion.mpr ⟨i,mem_closedBall.mpr M⟩
  apply (measure_mono Y).trans
  apply cover_volume _ _ (fun i ↦ mul_nonneg k.le (norm_nonneg _))
  intro s
  have z := d.chord_transfer x y r (fun i ↦ m (g i)) (fun i ↦ m (n i)) b q f S w s v A
  have H : A * (∑ i ∈ s, D i^2) ≤ 2*(L+1)+1 := z.trans (add_le_add le_rfl c₁)
  have h₀ : (∑ i ∈ s, (ratioCost * D i)^2 * π) =
      ratioCost^2 * π * ∑ i ∈ s, D i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h₀]
  apply le_of_mul_le_mul_left _ A₀
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ ratioCost^2*π)).trans
  exact (div_mul_cancel₀ _ p.ne').symm.le

end
end MandelbrotArea.Periods.Parapuzzle
