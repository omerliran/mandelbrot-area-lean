module

public import MandelbrotArea.RescaleSuffixTubeSpeed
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
# Local injectivity at the cutoff on paths avoiding strictly earlier roots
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

namespace SuffixTube
open Ramified Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap Univalent
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

open PhaseTube

public theorem injective (b : 1 ≤ K) (B : ℝ) (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {c x : ℂ} {k : ℕ} {r₀ : ℝ}, Control c k r₀ K B →
      c ∉ attracting → x ≠ c →
      Growth.Crossing (PhaseTube.region c k T η (r₀^2)) ((η/2)/8*r₀^2) c x →
      InjOn ((quad c)^[k]) (ball x (r₀^2/M)) := by
  obtain ⟨C,v,F⟩ := speed_bound b B (show 1 ≤ T+1 by linarith only [t]) (half_pos q)
    (by linarith only [r])
  let M := max C (16/η)
  have u : 1 ≤ M := v.trans (le_max_left _ _)
  have a := one_pos.trans_le u
  refine ⟨M,u,?_⟩
  intro c x k r₀ h s e g
  let d := r₀^2
  have o : 0 < d := sq_pos_of_pos h.pos
  have Z : PhaseTube.region c k T η d ⊆ PhaseTube.region c k (T+1) (η/2) d :=
    fun z m ↦ PhaseTube.enlarge r o m (by rw [dist_self];positivity)
  have A := Z (PhaseTube.inside g.reverse e.symm)
  have E := PhaseTube.inside g e
  have δ : d/M ≤ η/2/8*d := by
    have X := (div_le_iff₀ q).mp (show 16/η ≤ M from le_max_right _ _)
    rw [div_le_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_right X o.le]
  have L (z) (l : z ∈ ball x (d/M)) : z ∈ PhaseTube.region c k (T+1) (η/2) d :=
    PhaseTube.enlarge r o E (by linarith only [mem_ball.mp l,δ,mul_pos q o])
  apply inject_slow (div_pos o a) (fun _ j z l ↦ PhaseTube.free o (half_pos q) (L z l) j)
  intro i j z l
  have P : Growth.Crossing (PhaseTube.region c k (T+1) (η/2) d) (η/2/8*d) c z :=
    fun p r u ↦ u x (Z E) z (L z l)
      ((dist_comm x z).trans_le ((mem_ball.mp l).le.trans δ)) (g.mono Z p r u)
  rw [div_mul_eq_mul_div,div_le_iff₀ a,one_mul]
  exact (F h s j A (L z l) P).trans (le_max_left _ _)

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
