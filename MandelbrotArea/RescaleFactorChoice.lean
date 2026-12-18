module

public import MandelbrotArea.RescaleFactorAcross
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
# Uniform selection on the entire thickened set at each repeated visit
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

public theorem choice (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {n i : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (4*D) (n+1)) → Shielded c n B →
      a ∈ solid (band S D) → i ≤ n → critical n a = critical i a →
      (∀ x ∈ solid (band S D), ∀ j ≤ i, critical j x ≠ 0) →
      ∃ Y : ℂ → ℂ, Continuous Y ∧ (∀ x ∈ solid (band S D), (quad x)^[i] (Y x) = 0) ∧
        ∀ x ∈ band S D, Close Y x n C := by
  have J : 1 ≤ L+1 := by linarith only [l]
  obtain ⟨U,u,F⟩ := reach J b
  have W : 1 ≤ 4*U := by linarith only [u,b]
  obtain ⟨V,v,G⟩ := reach J W
  have k := W.trans v
  obtain ⟨T,t,H⟩ := terminal
    (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+V*(32*(L+1)*10^121))
  obtain ⟨C,w,E⟩ := across L (one_le_mul_of_one_le_of_one_le t k)
  refine ⟨C,w,?_⟩
  intro c a n i D S s p z g m y r h o j e X
  have A := band_radius z
  have M := band_connected g D
  have P := band_clear r
  have Q := contains p y
  obtain ⟨x,d,f⟩ := equal (band_compact m D) o (fun x t ↦ X _ t i le_rfl) e
    (fun _ t ↦ F s p A M P le_rfl Q t (shield h))
  have Z := G s p A M P j d Q f
  have R : clear c D (n+1) :=
    fun x t ↦ r _ y x (ball_subset_ball (by linarith only [p]) t)
  obtain ⟨u,I,O⟩ := H (i:=i) s (fun _ t ↦ Span.Barrier.compare s p l
    (by rw [dist_self];positivity) R k Z (t.trans j))
  obtain ⟨Y,Y₀,Y₁,Y₂⟩ := choose (band_compact m D) (Envelope.subset _ Q)
    (fun _ t _ d ↦ X _ t _ d.le) I
  refine ⟨Y,Y₀,Y₂,E p z g y r j Y₀ (fun _ t ↦ Y₂ _ (Envelope.subset _ t)) ?_⟩
  intro x d
  rw [Y₁,mul_assoc]
  exact O.trans (mul_le_mul_of_nonneg_left (Z x d) (zero_le_one.trans t))

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
