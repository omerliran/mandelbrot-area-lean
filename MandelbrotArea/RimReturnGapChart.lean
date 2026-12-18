module

public import MandelbrotArea.RimReturnGapNeutral
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Widths and inverse disks for all prefixes of a single pullback
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

/-- The chart at every intermediate time is univalent on the full disk. -/
public lemma prefix_sheet (h : Expansion.Pullback c y n R g) (l : i ≤ n) :
    Sheet ((quad c)^[i] ∘ g) := by
  have H := Backward.through h (Nat.sub_le n i)
  rw [show n-(n-i)=i by omega] at H
  exact ⟨H.ana,H.inj⟩

public lemma prefix_slope (h : Expansion.Pullback c y n R g) (i : ℕ) (p : v ∈ disk) :
    ‖deriv ((quad c)^[i] ∘ g) v‖ = ‖mulAt c (g v) i‖ * ‖deriv g v‖ := by
  rw [show deriv ((quad c)^[i] ∘ g) v = _ from
    ((state c (g v) i).2.comp v (h.ana _ p).differentiableAt.hasDerivAt).deriv,norm_mul]
  rfl

public lemma origin_slope (h : Expansion.Pullback c y n R g) (o : g 0 = c) (i : ℕ) :
    ‖deriv ((quad c)^[i] ∘ g) 0‖ = ‖dyn c i‖ * ‖deriv g 0‖ := by
  rw [prefix_slope h i origin,o]
  rfl

public lemma chart_size (h : Expansion.Pullback c y n R g) (o : g 0 = c) :
    ‖dyn c n‖ * ‖deriv g 0‖ = R := by
  have q := h.slope origin
  rw [o] at q
  exact q

public lemma prefix_omits (h : Expansion.Pullback c y n R g) (l : i < n) :
    c ∉ ((quad c)^[i+1] ∘ g) '' disk := by
  rintro ⟨v,p,q⟩
  have H := Backward.through h (Nat.sub_le n i)
  rw [show n-(n-i)=i by omega] at H
  apply Backward.omit_origin H (Nat.sub_pos_of_lt l)
  rw [comp_apply,iterate_succ_apply',quad] at q
  exact ⟨v,p,sq_eq_zero_iff.mp (add_right_cancel (q.trans (zero_add c).symm))⟩

public lemma prefix_width (h : Expansion.Pullback c y n R g) (o : g 0 = c) (l : i < n) :
    ‖dyn c (i+1)‖ * ‖deriv g 0‖ ≤ 4 * ‖critical i c‖^2 := by
  have U := (prefix_sheet h (Nat.succ_le_of_lt l)).quarter (prefix_omits h l)
  rwa [origin_slope h o,comp_apply,o,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow,← critical_eq] at U

public lemma enclose (h : Sheet g) (F₀ : Sheet ((quad c)^[n] ∘ g))
    (v : ((quad c)^[n] ∘ g) 0 = y)
    (p : 0 < D) (u : 4*D ≤ ‖deriv ((quad c)^[n] ∘ g) 0‖) :
    Backward.Inverse c y (g 0) n D := by
  let f := (quad c)^[n] ∘ g
  have a : AnalyticOnNhd ℂ f disk := F₀.ana
  change f 0 = y at v
  change 4*D ≤ ‖deriv f 0‖ at u
  have w := koebe_quarter a F₀.inj
  change ball (f 0) (‖deriv f 0‖/4) ⊆ f '' disk at w
  rw [v] at w
  let F := fun z : ℂ ↦ y+(D:ℂ)*z
  have m : MapsTo F disk (f '' disk) := by
    intro z l
    apply w
    rw [mem_ball,dist_eq_norm]
    unfold F
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp l)).trans_le (by linarith only [u])
  let T := invFunOn f disk
  have A : DiskMap f (f '' disk) :=
    DiskMap.of_bij a ⟨mapsTo_image _ _,F₀.inj,surjOn_image _ _⟩
  have t : T y = 0 := by simpa only [v] using A.bij.invOn_invFunOn.1 origin
  refine ⟨g ∘ T ∘ F,⟨p,?_,?_⟩,?_⟩
  · intro z l
    have E : AnalyticAt ℂ F z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (h.ana _ (invFunOn_pos (m l)).1).comp (f:=T ∘ F)
      ((A.inverse _ (m l)).comp E)
  · exact fun _ l ↦ (invFunOn_pos (m l)).2
  rw [comp_apply,comp_apply,show F 0 = y by simp [F],t]


public theorem prefix_inverse (h : Expansion.Pullback c y n R g) (o : g 0 = c)
    (l : i ≤ n) (p : 0 < D) (u : 4*D ≤ ‖dyn c i‖ * ‖deriv g 0‖) :
    Backward.Inverse c (critical i c) c i D := by
  have v : ((quad c)^[i] ∘ g) 0 = critical i c := by rw [comp_apply,o,critical_eq]
  have J := enclose ⟨h.ana,h.inj⟩ (prefix_sheet h l) v p
    (by rw [origin_slope h o]; exact u)
  rwa [o] at J

public lemma inner_cover (h : Expansion.Pullback c y n R g)
    (t : 8*dist x (g 0) < ‖deriv g 0‖) :
    ∃ v ∈ disk, ‖v‖ ≤ 1/2 ∧ g v = x := by
  have Q := Backward.narrow h (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have m : ‖deriv (Backward.restrict g (1/2)) 0‖ = ‖deriv g 0‖ / 2 := by
    let φ := fun z : ℂ ↦ ((1/2:ℝ):ℂ)*z
    have d : HasDerivAt φ ((1/2:ℝ):ℂ) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul ((1/2:ℝ):ℂ)
    have z : φ 0 = 0 := mul_zero _
    have T := (h.ana _ (show φ 0 ∈ disk by rw [z];exact origin)).differentiableAt.hasDerivAt.comp 0 d
    change ‖deriv (g ∘ φ) 0‖ = _
    rw [T.deriv,z,norm_mul,Complex.norm_real]
    norm_num
    ring
  have U : x ∈ ball (Backward.restrict g (1/2) 0) (‖deriv (Backward.restrict g (1/2)) 0‖/4) := by
    rw [mem_ball,m,show Backward.restrict g (1/2) 0 = g 0 by simp [Backward.restrict]]
    linarith only [t]
  obtain ⟨v,p,e⟩ := koebe_quarter Q.ana Q.inj U
  have j := Backward.inner (by norm_num : (0:ℝ)<1/2) p
  exact ⟨_,mem_ball_zero_iff.mpr (by linarith only [j]),j.le,e⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
