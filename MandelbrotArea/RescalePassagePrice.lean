module

public import MandelbrotArea.RescalePassageDerivative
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
# Bounded phase derivative for a shielded return with a coherent logarithm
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

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

public structure Accessible (c w : ℂ) (n : ℕ) (K M ε : ℝ) : Prop where
  hit : (quad c)^[n] w = 0
  near : ∀ z ∈ zeros c n, dist w c ≤ K*dist z c
  logs : ∃ S : Set ℂ, Coherent S M ε ∧ ChartLogs c w S {y | Earlier c n y}

public theorem price (k : 1 ≤ K) (M : ℝ) (e : 0 < ε) (b : 1 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c w : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → Accessible c w n K M ε → Rigidity.phaseValue c n w ≤ A := by
  obtain ⟨T,v,g,h,P⟩ := Growth.path M e
  let η := min v 1
  have u : 0 < η := lt_min h one_pos
  have q : η ≤ 1 := min_le_right _ _
  obtain ⟨N,m,F⟩ := PhaseTube.injective k B (by linarith only [g] : 1 ≤ T) u q
  obtain ⟨C,y,G⟩ := end_slope T m (show 0 < η/2/8 by positivity)
  have L := scale_one
  refine ⟨(C*(128*(K*scaleCost)*K*B))^2,by positivity,?_⟩
  intro c w n s t j
  have d : w ≠ c := by
    intro a
    apply LocalSize.no_zero s n
    rw [critical_eq]
    exact a ▸ j.hit
  have R : PhaseTube.Scale c n (dist w c) K B :=
    ⟨dist_pos.mpr d,k,b,j.near,t n le_rfl w j.hit⟩
  obtain ⟨S,H,U⟩ := j.logs
  have W : ∀ δ : ℝ, 0 < δ → Crossing (PhaseTube.region c n T η (dist w c))
      (δ*dist w c) c w := by
    intro δ p
    apply (P d H U _ p).mono
    exact fun z r ↦ ⟨r.1,fun x a ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans (r.2 x a)⟩
  have Z := G (iterate_entire c n) R.pos (fun _ a ↦ a.1) (fun _ _ d v ↦ F R s d v) W
  rw [(state c c n).2.deriv,(state c w n).2.deriv] at Z
  have I := R.slope s le_rfl R.last
  have X : ‖(orbit c w n).2‖*Real.sqrt (dist w c) ≤ C*(128*(K*scaleCost)*K*B) := by
    apply (mul_le_mul_of_nonneg_right Z (Real.sqrt_nonneg _)).trans
    rw [mul_assoc,mul_comm _ (Real.sqrt _)]
    exact mul_le_mul_of_nonneg_left I y.le
  have E := pow_le_pow_left₀ (by positivity) X 2
  rw [mul_pow,Real.sq_sqrt dist_nonneg,dist_comm w,dist_eq_norm] at E
  exact E

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
