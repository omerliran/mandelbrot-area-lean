module

public import MandelbrotArea.RimReturnExteriorRim
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# A central disk sends no mass to the rim on its first return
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

public lemma early (t : Room c n K ρ T) (m : ‖z‖ ≤ ‖critical n c‖) :
    ‖(quad c)^[n+1] z‖ ≤ (1+2*K)*‖critical n c‖ ∧
    ∀ j, 0 < j → j < n+1 → 500*(T*‖critical n c‖) ≤ ‖(quad c)^[j] z‖ := by
  have d : dist (quad c z) c ≤ ‖critical n c‖^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) m 2
  have b := d.trans t.inside
  constructor
  · have a := t.upper (x:=c) (by rw [dist_self];exact t.land.radius.le) b
    rw [← iterate_succ_apply,← critical_eq,dist_eq_norm] at a
    linarith only [a,norm_sub_norm_le ((quad c)^[n+1] z) (critical n c),
      mul_le_mul_of_nonneg_left d (norm_nonneg (dyn c n)),
      mul_le_mul_of_nonneg_right (t.scale.dyn.trans_le t.scale.upper)
        (norm_nonneg (critical n c))]
  rintro (_|j) y l
  · omega
  rw [iterate_succ_apply]
  exact t.land.prior (Nat.lt_of_succ_lt_succ l) (mem_closedBall.mpr b)

public lemma gap (s : Couple c r slack U) (t : Room c n K ρ T)
    (v : (1+2*K)*‖critical n c‖ < r/2) (p : r ≤ T*‖critical n c‖) :
    source c U (rim U r) ⊆ U \ closedBall 0 ‖critical n c‖ := by
  intro z m
  refine ⟨m.1,?_⟩
  intro d
  obtain ⟨a,h⟩ := early t (mem_closedBall_zero_iff.mp d)
  obtain ⟨k,x,b,g⟩ := first m
  have u := a.trans_lt v
  rcases lt_trichotomy k (n+1) with l|rfl|l
  · have w := mem_ball_zero_iff.mp (s.nice.outer b.1)
    linarith only [w,p,h k x l,s.nice.pos]
  · exact b.2 (mem_ball_zero_iff.mpr (u.trans_le (half s.nice.pos.le)))
  exact g (n+1) (Nat.succ_pos _) l (s.nice.inner (mem_ball_zero_iff.mpr
    (by linarith only [u,s.nice.pos])))

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
