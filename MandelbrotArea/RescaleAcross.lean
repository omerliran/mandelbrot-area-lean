module

public import MandelbrotArea.RescaleFall
public import MandelbrotArea.RimReturnGapInverse
public import MandelbrotArea.FoldCoverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Disjointness of terminal inverse branches and early folds
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

/-- A connected set mapping into the inner half of the pullback disk
cannot cross from one inverse branch to another. -/
public lemma stays (h : Pullback c w m R g) (k : IsPreconnected U)
    (b : ∀ z ∈ U, 2*dist ((quad c)^[m] z) w ≤ R) (e : g 0 ∈ U) :
    U ⊆ g '' disk := by
  have a : closedBall (0:ℂ) (1/2) ⊆ disk := closedBall_subset_ball (by norm_num)
  have s := (isCompact_closedBall (0:ℂ) (1/2)).image_of_continuousOn
    (h.ana.continuousOn.mono a)
  have j := DiskMap.of_bij h.ana ⟨mapsTo_image _ _,h.inj,surjOn_image _ _⟩
  intro z hz
  by_contra v
  obtain ⟨_,t,⟨u,d,rfl⟩,x⟩ := k _ _ (j.openImage _ isOpen_ball Subset.rfl)
    s.isClosed.isOpen_compl (fun _ _ ↦ or_iff_not_imp_left.mpr fun l i ↦ l (image_mono a i))
    ⟨_,e,0,Charts.center_mem,rfl⟩ ⟨z,hz,fun y ↦ v (image_mono a y)⟩
  have l := b _ t
  rw [h.solves u d,dist_eq_norm,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg h.pos.le] at l
  exact x ⟨u,mem_closedBall_zero_iff.mpr (le_of_mul_le_mul_left (by linarith only [l]) h.pos),rfl⟩

public lemma no_fold (h : Backward.Inverse c (critical n c) (critical (n-(m+1)) c)
    (m+1) R) (p : 2*(r+‖critical n c‖) ≤ R)
    (a : Folds.Encounter c c n r m) : False := by
  obtain ⟨u,U,b,y,t,v⟩ := a
  obtain ⟨g,j,k⟩ := h
  have h' := Backward.through j (Nat.le_succ m)
  rw [Nat.add_sub_cancel_left,iterate_one] at h'
  have f : (quad c ∘ g) 0 ∈ U := by
    rw [comp_apply,k,critical_eq,← iterate_succ_apply' (quad c) (n-(m+1)) c,show (n-(m+1)).succ = n-m by omega]
    exact t
  have d (z) (i : z ∈ U) : 2*dist ((quad c)^[m] z) (critical n c) ≤ R := by
    rw [dist_eq_norm]
    linarith only [norm_sub_le ((quad c)^[m] z) (critical n c),mem_ball_zero_iff.mp (v i),p]
  obtain ⟨z,i,e⟩ := stays h' b d f y
  change g z^2+c = c at e
  have t' : g z = 0 := by simpa using e
  exact Backward.omit_origin j (Nat.succ_pos m) ⟨z,i,t'⟩

open Ramified.Landing.FullPull.Gap (entry_inverse price_pos)

@[expose] public def reachCost (T : ℝ) : ℝ :=
  (8*Ramified.Landing.FullPull.Gap.price+2)*(T+1)

public lemma reachCost_large (t : 1 ≤ T) : T+1 < reachCost T := by
  have a := price_pos
  unfold reachCost
  linarith only [mul_pos a (by linarith only [t] : 0 < T+1),t]

/-- A second small visit occurs no earlier than the complementary
index. It may coincide with the first visit. -/
public theorem accompanied (s : c ∉ attracting) (t : 1 ≤ T)
    (a : Folds.Encounter c c n (T*‖critical n c‖) m) :
    ∃ k < n, n ≤ k+m+1 ∧ ‖critical k c‖ < reachCost T*‖critical n c‖ := by
  by_contra! d
  have u := a.early.1
  have q := norm_pos_iff.mpr (LocalSize.no_zero s n)
  let R := reachCost T*‖critical n c‖
  have l : ‖critical n c‖ < R :=
    lt_mul_of_one_lt_left q (by linarith only [t,reachCost_large t])
  have g : Backward.Clear c (critical (n-(m+1)) c) (m+1) R := by
    intro i b
    rw [critical_eq,← iterate_add_apply,← critical_eq]
    exact d _ (by omega) (by omega)
  have e : (quad c)^[m+1] (critical (n-(m+1)) c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.add_sub_of_le u,← critical_eq]
  have w := entry_inverse g (q.trans l) (by rwa [e])
    (fun _ _ b ↦ s (mem_iUnion.mpr ⟨_,b⟩))
  rw [e] at w
  apply no_fold w _ a
  rw [le_div_iff₀ (mul_pos (by norm_num) price_pos)]
  unfold R reachCost
  linarith only [q,mul_le_mul_of_nonneg_right t q.le]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
