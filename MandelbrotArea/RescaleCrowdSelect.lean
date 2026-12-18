module

public import MandelbrotArea.RescaleCrowdDisks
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
# Separated covering disks on a forced chain of terminal roots
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public theorem select (s : c ∉ attracting) (b : 1 ≤ B) (a : 1 ≤ A)
    (l : 2*A+2 ≤ L) (p : 0 < ε) (t : 0 < δ) (j : δ ≤ 1)
    (v : 4*scaleCost*ε*(50688*π*L) < δ)
    (u : 4*ε ≤ 8*δ*B) (d : ((m:ℝ)+1)*(8*δ)*B ≤ 1)
    (sh : Shielded c n B) (w : Chain c y n B ε) (g : dist y c ≤ A*‖critical n c‖^2) :
    ∃ F : Fin m → ℂ, Disks c n m (δ*‖critical n c‖^2) (L*‖critical n c‖^2) F := by
  let Z := ‖critical n c‖^2
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have R : 0 < Z := sq_pos_of_pos r
  have h := one_pos.trans_le b
  have k : ((m:ℝ)+1)*(8*δ*Z) ≤ unit c n B := by
    change _ ≤ Z/B
    rw [le_div_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_right d R.le]
  have K : 4*(ε*unit c n B) ≤ 8*δ*Z := by
    change 4*(ε*(Z/B)) ≤ _
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_right u R.le]
  obtain ⟨F,f,G⟩ := spread (by positivity) k K w
  have o : 1 ≤ L := by linarith only [a,l]
  refine ⟨F,by positivity,by positivity,fun i ↦ (f i).1.root,?_,
    fun i ↦ (f i).1.rapid p t (by linarith only [a,l] : 4 ≤ L) v r,?_,?_⟩
  · intro i
    have D : δ*B ≤ 1 := by
      linarith only [d,show 0 ≤ (m:ℝ)*δ*B by positivity,show 0 ≤ δ*B by positivity]
    have N := sh n le_rfl (F i) (f i).1.root
    apply le_of_mul_le_mul_left _ h
    linarith only [N,mul_le_mul_of_nonneg_right D (sq_nonneg ‖critical n c‖)]
  · intro i j e
    exact lt_of_eq_of_lt (by unfold Z;ring : 4*(δ*‖critical n c‖^2)=8*δ*Z/2) (G i j e)
  intro i z e
  have M : unit c n B ≤ Z := div_le_self R.le b
  have Y : dist z (F i) ≤ δ*Z := mem_closedBall.mp e
  change dist z c ≤ L*Z
  change dist y c ≤ A*Z at g
  linarith only [dist_triangle z (F i) c,dist_triangle (F i) y c,Y,
    mem_closedBall.mp (f i).2,dist_comm c y,M,g,mul_le_mul_of_nonneg_right l R.le,
    mul_le_mul_of_nonneg_right j R.le]

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
