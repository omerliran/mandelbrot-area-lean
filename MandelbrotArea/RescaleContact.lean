module

public import MandelbrotArea.RescalePair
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
# Localization of any arbitrarily tight pair at the parameter under test
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts Cluster

public theorem bunch_or_pair (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ℝ, 0 < M → ∃ q : ℕ,
      ∀ {c : ℂ} {H : ↑components}, c ∈ exceptional → Gap c H δ →
        ¬NearPair c (period H-1) K M → Bunch c H (δ/2) q := by
  obtain ⟨K,u,h⟩ := count_or_pair (Contacts.ratio δ)
  refine ⟨K,u,fun M b ↦ ?_⟩
  obtain ⟨q,t⟩ := h M b
  refine ⟨q,?_⟩
  intro c H s d e
  obtain ⟨R,D,v,l,m,r,f,g⟩ := d.core p s.2
  exact bunch_of_few d.1 (t s v l m r f g e) (center_dist_pos s.2 H) (half_pos p)

public theorem forced_pair (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ {A M : ℝ}, 0 < A → 0 < M →
        ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n → NearPair c n K M := by
  obtain ⟨K,u,h⟩ := bunch_or_pair p
  refine ⟨K,u,?_⟩
  intro c s d A M a b
  obtain ⟨q,g⟩ := h M b
  by_contra! v
  apply d
  apply equal_coverage s.2 q (half_pos p) a
  refine v.mono ?_
  rintro n ⟨m,l,f⟩
  obtain ⟨y,t⟩ := gap_at_gain s.2 (p.trans_le l)
  exact ⟨closest c n,by omega,g s (t.weaken l) (by rwa [y,Nat.add_sub_cancel]),by rwa [y]⟩

/-- A decrease in the inverse separation proportional to log B
suffices for a jump with annular ratio B². -/
public theorem NearPair.timed (s : c ∈ exceptional) (a : 1 ≤ K) (b : 144 ≤ B)
    (u : 2*(K+1)+1 ≤ B^2) (t : NearPair c n K (separation B)) :
    ∃ w i j, (∀ y ∈ zeros c n, dist w c ≤ (K+1) * dist y c) ∧
      (∀ m < n, ‖(quad c)^[m] w‖ ≤ 10000) ∧ Timed c w n B i j := by
  obtain ⟨d,A,x,y,p,e,f,z,l,g,h,o,k⟩ := t
  obtain ⟨w,v,L,W,P,r⟩ := pair s p e f z l g h o a b k
  obtain ⟨i,j,m⟩ := W.finish (fun _ _ g ↦ s.2 (mem_iUnion.mpr ⟨_,g⟩))
    b (by norm_num) (by unfold width; linarith) P u
  exact ⟨w,i,j,P,r,m⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
