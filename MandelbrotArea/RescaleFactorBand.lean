module

public import MandelbrotArea.RescaleFactorShort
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
# A closed neighborhood of the reference set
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

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

@[expose] public def band (S : Set ℂ) (D : ℝ) : Set ℂ :=
  {x | ∃ y ∈ S, dist x y ≤ D}

public lemma contains (p : 0 < D) (o : c ∈ S) : c ∈ band S D :=
  ⟨c,o,by rw [dist_self];exact p.le⟩

public lemma band_ball (o : c ∈ S) : closedBall c D ⊆ band S D :=
  fun _ m ↦ ⟨_,o,mem_closedBall.mp m⟩

public lemma band_image (S : Set ℂ) (D : ℝ) :
    band S D = (fun x : ℂ × ℂ ↦ x.1+x.2) '' (S ×ˢ closedBall 0 D) := by
  ext x
  constructor
  · rintro ⟨y,g,e⟩
    refine ⟨(y,x-y),⟨g,?_⟩,add_sub_cancel _ _⟩
    exact mem_closedBall_zero_iff.mpr (by rwa [← dist_eq_norm])
  rintro ⟨⟨y,z⟩,⟨g,e⟩,rfl⟩
  exact ⟨y,g,(dist_self_add_left z y).le.trans (mem_closedBall_zero_iff.mp e)⟩

public lemma band_compact (k : IsCompact S) (D : ℝ) : IsCompact (band S D) := by
  rw [band_image]
  exact (k.prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)

public lemma band_connected (k : IsPreconnected S) (D : ℝ) : IsPreconnected (band S D) := by
  rw [band_image]
  exact (k.prod (convex_closedBall _ _).isPreconnected).image _
    (continuous_fst.add continuous_snd).continuousOn

public lemma band_radius (u : S ⊆ closedBall c (L*D)) :
    band S D ⊆ closedBall c ((L+1)*D) := by
  rintro x ⟨y,g,e⟩
  rw [mem_closedBall]
  linarith only [e,mem_closedBall.mp (u g),dist_triangle x y c]

public lemma band_clear (v : ∀ y ∈ S, clear y (4*D) n) :
    ∀ x ∈ band S D, clear x (3*D) n := by
  rintro x ⟨y,g,e⟩ z t
  exact v y g z (mem_ball.mpr (by linarith only [dist_triangle z x y,mem_ball.mp t,e]))

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
