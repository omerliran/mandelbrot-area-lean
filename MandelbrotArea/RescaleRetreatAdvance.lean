module

public import MandelbrotArea.RescaleRetreatLate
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
# Clearance propagates across the missing terminal orders on connected sets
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

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public theorem advance_set (m : ℕ) (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) :
    ∃ γ R : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < R ∧ ∀ {c : ℂ} {n j : ℕ} {r : ℝ} {S : Set ℂ},
      c ∈ exceptional → Shielded c n B → r = ‖critical n c‖ → r ≤ R →
      0 < j → n ≤ j+m → Clear c j r T η S → Clear c n r T γ S := by
  obtain ⟨α,p,_,H⟩ := delay m
  let γ := min (α*η/2) (1/B)
  have g : 0 < γ := lt_min (by positivity) (by positivity)
  have k : γ ≤ 1 := (min_le_right _ _).trans (div_le_self zero_le_one b)
  have X : 2*γ ≤ α*η := by linarith only [show γ ≤ α*η/2 from min_le_left _ _]
  obtain ⟨C,o,G⟩ := reached b (by linarith only [t] : 1 ≤ T+1) g k
  let L := 1+C*(256*scaleCost*B^2)
  have a := one_pos.trans_le scale_one
  have d : 0 < L := by unfold L;positivity
  refine ⟨γ,1/(16*6^m)/L,g,k,by positivity,?_⟩
  rintro c n j _ S s h rfl m₀ i l w
  let r := ‖critical n c‖
  have R : 0 < r := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  have e := sq_pos_of_pos R
  let P := fun z ↦ ∃ V : Set ℂ, Clear c n r (T+1) γ V ∧ z ∈ V
  have U : P c := by
    refine ⟨{c},⟨rfl,isPreconnected_singleton,?_⟩,rfl⟩
    rintro x (rfl : x = c)
    refine ⟨by rw [dist_self];positivity,?_⟩
    rintro y ⟨i,l,z⟩
    rw [dist_comm]
    apply (mul_le_mul_of_nonneg_right (show γ ≤ 1/B from min_le_right _ _) e.le).trans
    rw [one_div,inv_mul_le_iff₀ (one_pos.trans_le b)]
    exact h i l.le y z
  have Y (z) (m : z ∈ S) (Pz : P z) : Free c z n (α*(η*r^2)) := by
    obtain ⟨V,W,l'⟩ := Pz
    apply H s i l (mul_pos q e) (w.clean m).2
    have E := G s.2 h rfl W (Envelope.subset _ l')
    apply le_trans _ ((le_div_iff₀' d).mp m₀)
    have J := PhaseTube.shielded_slope s.2 b h
    rw [critical_step] at J
    have Q := dist_triangle ((quad c)^[n] z) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at Q
    unfold L
    linarith only [Q,E,mul_le_mul_of_nonneg_left J (show 0 ≤ C*‖critical n c‖ by positivity),
      show 0 ≤ C*‖critical n c‖^2*‖dyn c n‖ by positivity]
  refine ⟨w.base,w.conn,?_⟩
  intro x h'
  have F : P x := by
    apply PhaseHull.cross w.conn w.base h' (mul_pos g e) P U
    intro z m y _ J Pz
    have A := Y z m Pz
    obtain ⟨V,H,v⟩ := Pz
    refine ⟨V ∪ closedBall z (γ*r^2),⟨Or.inl H.base,H.conn.union z v
      (mem_closedBall_self (by positivity)) (convex_closedBall _ _).isPreconnected,?_⟩,
      Or.inr (mem_closedBall.mpr (by rwa [dist_comm]))⟩
    rintro y (m'|m')
    · exact H.clean m'
    refine ⟨by linarith only [dist_triangle y z c,mem_closedBall.mp m',(w.clean m).1,
      mul_le_mul_of_nonneg_right k e.le],?_⟩
    intro t i'
    linarith only [dist_triangle z y t,dist_comm z y,mem_closedBall.mp m',A t i',
      mul_le_mul_of_nonneg_right X e.le]
  refine ⟨(w.clean h').1,?_⟩
  intro z y
  linarith only [Y _ h' F z y,mul_le_mul_of_nonneg_right X e.le,mul_pos g e]

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
