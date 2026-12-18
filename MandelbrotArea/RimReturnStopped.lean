module

public import MandelbrotArea.RimReturnCompact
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
# All intermediate marks of a stopped inverse on a fixed interior disk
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

namespace Stop

variable (st : Stop c S n i d g)
include st

/-- All earlier inverse branches in the same disk. -/
public lemma image (l : j ≤ i) :
    Chart c d (i-j) (linear d) ((quad c)^[j] ∘ g) := by
  have e (z) (m : z ∈ disk) :
      (quad c)^[i-j] (((quad c)^[j] ∘ g) z) = linear d z := by
    rw [comp_apply,← iterate_add_apply,Nat.sub_add_cancel l,st.chart.solves _ m]
  refine ⟨st.chart.target,st.chart.base,st.chart.bound,⟨?_,?_⟩,e⟩
  · exact fun _ t ↦ ((Envelope.entire c j).analyticAt _).comp (st.chart.source.ana _ t)
  intro x a y b d
  apply st.chart.target.inj a b
  rw [← e _ a,← e _ b,d]

public lemma reaches (a : Contraction.First c R τ n S) (p : R ≤ d)
    (m : R ≤ d*r) (l : j < i) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ R ≤ ‖(quad c)^[j] (g w)‖ := by
  have s := st.le
  obtain ⟨y,b,k⟩ := Interior.witness a (show j+(n-i) < n by omega)
  rw [iterate_add_apply] at k
  obtain ⟨w,_,e,z⟩ := st.near a p (mem_image_of_mem ((quad c)^[n-i]) b)
  exact ⟨w,le_of_mul_le_mul_left (z.le.trans m) (a.pos.trans_le p),e.symm ▸ k⟩


public lemma guard (a : Contraction.First c R τ n S) (p : R ≤ d)
    (m : R ≤ d*r) (u : r < 1) (l : j < i) :
    R ≤ stretch r * ‖(quad c)^[j] (g 0)‖ := by
  obtain ⟨w,e,b⟩ := st.reaches a p m l
  exact b.trans (compact_radius (st.image l.le) (by omega) u e).1

end Stop

/-- The entire interior of a stopped disk is controlled on the last
i steps. Expansion is required only of a suffix beginning at a bounded
multiple of R. No condition is imposed on the intervening visits. -/
public theorem Missing.stopped (b : Missing c) (h : 0 ≤ r) (u : r < 1)
    (k : 0 < K) (l : 0 < L) (o : 0 < C) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R τ S n i d g j v}, Contraction.First c R τ n S → R < δ →
      Stop c S n i d g → R ≤ d → R ≤ d*r → d ≤ L*R →
      j < i → ‖v‖ ≤ r → ‖(quad c)^[j] (g v)‖ ≤ C*R →
      K ≤ ‖mulAt c ((quad c)^[j] (g v)) (i-j)‖ ∧
        R ≤ ‖(quad c)^[j] (g v)‖ + ε*R ∧
        ∀ w, ‖w‖ ≤ r → dist ((quad c)^[j] (g v)) ((quad c)^[j] (g w)) ≤ ε*R := by
  have t : 0 < stretch r := by unfold stretch;have := sub_pos.mpr u;positivity
  obtain ⟨δ,p,x⟩ := b.small_sheet (show 0 < 1 / stretch r by positivity) u k l o e
  refine ⟨δ,p,?_⟩
  intro R τ S n i d g j v a f st z m y q w c₀
  have H (l) (s : l < i-j) :
      1 / stretch r * R ≤ ‖(quad c)^[l] (((quad c)^[j] ∘ g) 0)‖ := by
    rw [comp_apply,← iterate_add_apply,div_mul_eq_mul_div,div_le_iff₀' t,one_mul]
    exact st.guard a z m u (by omega)
  obtain ⟨D,F⟩ := x a.pos f (by omega : 0 < i-j) (a.pos.trans_le z) y
    (st.image q.le) H w c₀
  obtain ⟨v₀,y₀,L₀⟩ := st.reaches a z m q
  refine ⟨D,?_,F⟩
  have Y := F _ y₀
  rw [comp_apply,comp_apply,dist_comm] at Y
  have V := dist_triangle ((quad c)^[j] (g v₀)) ((quad c)^[j] (g v)) 0
  rw [dist_zero_right,dist_zero_right] at V
  linarith only [V,L₀,Y]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
