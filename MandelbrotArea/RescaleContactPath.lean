module

public import MandelbrotArea.RescaleAllStrands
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform paths from the critical value to a marked preimage
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

public lemma path_of_hits (H : ℝ) (q : ℕ) :
    ∃ K η : ℝ, 2 ≤ K ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ m : Meeting, m.H = H → Hits m q → m.g m.c ≠ m.c →
        ∀ δ : ℝ, 0 < δ → Crossing (Tube m.c {y | Earlier m.c m.n y}
          K η (dist (m.g m.c) m.c)) (δ*dist (m.g m.c) m.c) m.c (m.g m.c) := by
  obtain ⟨K,η,t,p,h⟩ := path (radiusLog H q) (meshSize_pos (radiusLog_nonneg H q) H)
  refine ⟨K,min η 1,t,lt_min p one_pos,min_le_right _ _,?_⟩
  rintro m rfl u e δ o
  have w := complete_of_hits u
  by_cases a : Anchor m (radiusLog m.H q)
  · apply (h e (coherent_lifts a) (chart w) δ o).mono
    exact fun z b ↦ ⟨b.1,fun y v ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans (b.2 y v)⟩
  apply Crossing.convex (convex_closedBall _ _) (unanchored w a t (min_le_right _ _))
    (mul_pos o (dist_pos.mpr e)) (mem_closedBall_self dist_nonneg)
  exact mem_closedBall.mpr le_rfl

/-- The constants depend only on the margin in the parameter disk.
The path avoids every preimage of smaller depth, including those
whose branches never enter the parameter disk. -/
public theorem contact_path (H : ℝ) :
    ∃ K η : ℝ, 2 ≤ K ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ {c w : ℂ} {R r D : ℝ} {n : ℕ}, 0 < r → Core c R r D H →
        clear c R n → w ∈ marks c n R r → w ≠ c →
        ∀ δ : ℝ, 0 < δ → Crossing (Tube c {y | Earlier c n y} K η (dist w c))
          (δ*dist w c) c w := by
  obtain ⟨q,s⟩ := capacity (H+1) Contacts.width_pos
  obtain ⟨K,η,t,p,l,h⟩ := path_of_hits (2*H) q
  refine ⟨K,η,t,p,l,?_⟩
  rintro c w R r D n v b a ⟨g,z,rfl,x,y,j⟩ e
  have sub : ball c (r+D/2) ⊆ ball c R :=
    ball_subset_ball (by linarith only [b.room,b.pos])
  let m : Meeting := ⟨c,r+D/2,r,D/2,2*H,n,x,g,v,
    ⟨half_pos b.pos,by linarith,by linarith only [b.scale]⟩,
    fun _ k ↦ a _ (sub k),ball_subset_closedBall y,j,
    z.ana.mono sub,fun _ k ↦ z.ends _ (sub k)⟩
  apply h m rfl _ e
  exact count_contacts s (half_pos b.pos) (r:=r+D/2) (by linarith only [b.room])
    (by linarith only [b.scale]) a le_rfl z

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
