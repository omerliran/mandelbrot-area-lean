module

public import MandelbrotArea.RescaleShieldSamples
public import MandelbrotArea.RescaleMarginBlock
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
# Uniform estimates on windows selected by the return size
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

open Ramified.Landing.FullPull.Gap

public lemma combine (s : c ∉ attracting) (v : 0 < γ) (u : (1+γ)^2 ≤ 1+δ)
    (g : gain c n < γ) (d : proximity c n < (1+γ)*proximity c m) :
    proximity c (n-1) < (1+δ)*proximity c m := by
  apply (Margins.from_gain s g).trans_le
  exact (mul_le_mul_of_nonneg_left d.le (by positivity)).trans
    (by rw [← mul_assoc,← sq];exact mul_le_mul_of_nonneg_right u (proximity_pos s m).le)

/-- At arbitrarily late times, all the indicated relative estimates
hold at once. The bound on the derivative is absolute. Both the
radius threshold and the shield factor may depend on δ. -/
public theorem slow_windows :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ B ε : ℝ, 1 ≤ B ∧ 0 < ε ∧
      ∀ c : ℂ, InfiniteReturns c → ¬Ample c → ∀ r : ℝ, 0 < r →
        ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n+1)‖ ≤ A ∧ Shielded c n B ∧
          ∀ m : ℕ, 6^m*‖critical n c‖ ≤ ε →
            proximity c (n-1) < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨A,t,H⟩ := shielded_samples
  have p : 1 ≤ A := by linarith only [t]
  refine ⟨A,p,?_⟩
  intro δ h
  obtain ⟨γ,v,u⟩ := small_step h
  obtain ⟨K,k,Y⟩ := Local.quiet_scaled p v
  obtain ⟨B,b,J⟩ := H K (zero_le_one.trans k)
  obtain ⟨ε,q,F⟩ := length v b
  refine ⟨B,ε,b,q,?_⟩
  intro c s z r e
  have a := s.exceptional_mem
  apply ((J c s r e).and_eventually (Y a z (one_pos.trans_le p))).mono
  rintro n ⟨⟨d,w,x,y⟩,g⟩
  exact ⟨d,w,y,fun m l ↦ combine a.2 v u (g w x) (F a y l)⟩

/-- One sufficient test uses only the earlier root scale and a
cumulative change in center distances. No individual gain is required. -/
public theorem long_coverage (s : InfiniteReturns c) (p : 0 < δ)
    (g : ∀ A B ε : ℝ, 1 ≤ A → 1 ≤ B → 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in atTop, ‖critical n c‖ < r → ‖dyn c (n+1)‖ ≤ A → Shielded c n B →
        ∃ m : ℕ, 6^m*‖critical n c‖ ≤ ε ∧
          (1+δ)*proximity c (n+1+m) ≤ proximity c (n-1)) : Ample c := by
  by_contra w
  obtain ⟨A,a,Y⟩ := slow_windows
  obtain ⟨B,ε,b,t,H⟩ := Y δ p
  obtain ⟨r,h,X⟩ := g A B ε a b t
  obtain ⟨_,⟨u,v,l,f⟩,j⟩ := ((H c s w r h).and_eventually X).exists
  obtain ⟨m,q,y⟩ := j u v l
  exact (f m q).not_ge y

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
