module

public import MandelbrotArea.RimReturnGapCoupledTransfer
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
# Separation from all noncontacting roots of equal or lower depth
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

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {X Y Z : ℂ → ℂ}

/-- The argument for earlier roots also applies at equal depth
when that branch misses the diagonal throughout the parameter disk. -/
public theorem noncontact (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {R D r : ℝ} {i k : ℕ} {X Z : ℂ → ℂ},
    0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*B → clear c R k → Pull c R k X →
    a ∈ closedBall c r → X a = a → i ≤ k → Pull c R i Z →
    (∀ t ∈ ball c R, Z t ≠ t) → dist c (Z c) ≤ C * dist (X c) (Z c) := by
  obtain ⟨q,s⟩ := capacity (B+5) Contacts.width_pos
  obtain ⟨C,b,j⟩ := FewHits.across (q+q) B (le_refl 1)
  refine ⟨C,b,?_⟩
  intro c a R D r i k X Z p o l m h t v e u d y
  have w := mem_closedBall_self (x:=c) o.le
  have sub : closedBall c r ⊆ ball c R := closedBall_subset_ball (by linarith)
  have f (z) (v₀ : z ∈ ball c R) : X z ≠ Z z := by
    intro E
    apply y a (sub v)
    rw [← (agreement h v₀ le_rfl u t d E).2 (sub v),e]
  have q' := ratio_hits s p (r:=r+5*D) (by linarith) (by linarith) h u d t f
  have nz (z) (v : z ∈ ball c (r+5*D)) : Graphs.relative id Z X z ≠ 0 := by
    have i := ball_subset_ball (by linarith : r+5*D ≤ R) v
    exact div_ne_zero (sub_ne_zero.mpr (y z i).symm) (sub_ne_zero.mpr (f z i))
  have base : 1 ≤ 1 * ‖(Graphs.relative id Z X a)⁻¹‖ := by
    have i := sub_ne_zero.mpr (f a (sub v))
    rw [e] at i
    rw [Graphs.relative,id_eq,e,div_self i,inv_one,norm_one,one_mul]
  have a' := j (invert_hits q' nz) (fun z v ↦ inv_ne_zero (nz z v)) p le_rfl m v w base
  rwa [Graphs.relative,id_eq,inv_div,norm_div,← mul_div_assoc,le_div_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr (y c (sub w)).symm)),one_mul,← dist_eq_norm,
    ← dist_eq_norm] at a'

public theorem Apart.fiber (h : Apart c R j Y)
    (l : i ≤ j) (u : j ≤ k) (v : clear c R k) (p : 0 < R) (g : Pull c R k Y)
    (e : (quad c)^[i] z = (quad c)^[i] (Y c)) :
    ∃ Z, Pull c R k Z ∧ Z c = z ∧ ∀ t ∈ ball c R, Z t ≠ t := by
  have O := mem_ball_self (x:=c) p
  obtain ⟨Z,D,A⟩ := Punctures.extend v O le_rfl ((after e (l.trans u)).trans (g.ends _ O))
  refine ⟨Z,D,A,?_⟩
  intro t m b
  have U : (quad c)^[i] (Z c) = (quad c)^[i] (Y c) := A.symm ▸ e
  have W := Pull.unique (shift D (l.trans u)) (shift g (l.trans u)) v (Nat.sub_le _ _)
    O U m
  apply h.earlier l _ m
  simpa only [b,critical_eq] using W

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
