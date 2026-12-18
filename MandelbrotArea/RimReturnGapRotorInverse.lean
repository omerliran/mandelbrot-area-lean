module

public import MandelbrotArea.RimReturnGapRotorLabels
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A local obstruction to a large inverse produces a shorter witness
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Rotor
variable {θ ν μ : ℝ}

public lemma clear (h : Guided c n k L η) : ClearDisk c k (L^2/4) := by
  obtain ⟨R,f,Y,z,v,_⟩ := h.chart
  have p := h.pos
  have T : ball c (L^2/4) ⊆ f '' disk := by
    apply Subset.trans _ (koebe_quarter Y.ana Y.inj)
    rw [z]
    exact ball_subset_ball (by linarith only [v])
  refine ⟨by positivity,?_,?_⟩
  · intro x j y i u
    obtain ⟨a,b,rfl⟩ := T j
    obtain ⟨d,e,rfl⟩ := T i
    exact congrArg f ((prefix_sheet Y h.short.le).inj b e u)
  intro i l x g q
  linarith only [mem_ball.mp g,h.safe (l.trans_lt h.short) q]

public theorem blocked (h : Guided c n k L η) (p : 0 < R)
    (a : i ≤ k+1) (b : 0 < m) (e : m < i)
    (t : ¬ Backward.Inverse c (critical i c) (critical m c) (i-m) R) :
    ∃ j < i-m, dist (critical j c) (critical i c) < R ∧
      L^2*‖dyn c j‖ < 64*R := by
  have r := h.pos
  by_contra! u
  have Z : ∀ j ≤ i-m, Backward.Inverse c (critical i c) (critical (i-j) c) j R := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Backward.trivial_inverse _ p
    | succ j ih =>
      intro l
      obtain ⟨g,q,w⟩ := ih (by omega)
      apply Backward.advance q
      · rw [w,show i-j=i-(j+1)+1 by omega]
        rfl
      intro v
      have V : L^2/8 ≤ dist (g 0) c := by
        rw [w,show i-j=i-j-1+1 by omega,square_distance]
        have A := pow_le_pow_left₀ r.le (h.earlier (i-j-1) (by omega)) 2
        linarith only [A,sq_nonneg L]
      have I := (clear h).injective (show j ≤ k by omega)
      obtain ⟨H,U⟩ := Rescaling.crossing q v (show 0 < L^2/8 by positivity)
        (I.mono (ball_subset_ball (by linarith only [sq_nonneg L]))) V
      linarith only [u j (by omega) H,U]
  apply t
  simpa only [Nat.sub_sub_self e.le] using Z (i-m) le_rfl

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
