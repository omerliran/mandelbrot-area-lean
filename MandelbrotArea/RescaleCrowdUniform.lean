module

public import MandelbrotArea.RescaleCrowdSelect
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
# An arbitrary prescribed number of branches at late shielded improvements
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

public lemma choice (m : ℕ) (b : 1 ≤ B) (l : 1 ≤ L) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      4*scaleCost*ε*(50688*π*L) < δ ∧ 4*ε ≤ 8*δ*B ∧ ((m:ℝ)+1)*(8*δ)*B ≤ 1 := by
  let δ := 1 / (((m:ℝ)+1)*8*B)
  let W := 4*scaleCost*(50688*π*L)
  have A := one_pos.trans_le scale_one
  have t := one_pos.trans_le l
  have p := one_pos.trans_le b
  have u : 1 ≤ ((m:ℝ)+1)*8*B := one_le_mul_of_one_le_of_one_le
    (by linarith only [Nat.cast_nonneg (α:=ℝ) m]) b
  have v : δ ≤ 1 := (div_le_one (one_pos.trans_le u)).mpr u
  have e : 0 < δ := by unfold δ;positivity
  have Q : 0 < W := by unfold W;positivity
  have G : 0 < δ/(W+1) := by positivity
  have H : δ/(W+1) ≤ δ := div_le_self e.le (by linarith only [Q])
  refine ⟨δ,δ/(W+1),e,v,G,H.trans v,?_,?_,?_⟩
  · have h := div_mul_cancel₀ δ (show W+1 ≠ 0 by positivity)
    change 4*scaleCost*(δ/(W+1))*(50688*π*L) < δ
    calc
      _ = δ/(W+1)*W := by unfold W;ring
      _ < δ := by linarith only [G,h]
  · linarith only [H,e,mul_le_mul_of_nonneg_left b e.le]
  exact le_of_eq (by unfold δ;field_simp)

public theorem disks (p : 0 < δ) (b : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ N : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∀ {c : ℂ}, c ∉ attracting →
      ¬Ample c → ∀ᶠ n in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
        ∃ F : Fin N → ℂ, Disks c n N (σ*‖critical n c‖^2) (L*‖critical n c‖^2) F := by
  obtain ⟨A,a,G⟩ := forced p b
  have l : 1 ≤ 2*A+2 := by linarith only [a]
  refine ⟨2*A+2,l,?_⟩
  intro N
  obtain ⟨σ,ε,t,j,q,u,v,y,k⟩ := choice N b l
  refine ⟨σ,t,?_⟩
  intro c s f
  filter_upwards [G s f q u] with n H
  intro m h w g
  obtain ⟨z,_,d,X⟩ := H h w g
  exact select s b a le_rfl q t j v y k h X d

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
