module

public import MandelbrotArea.RimReturnGapDebitCost
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# A comparable visit in the last j + 1 iterates with a logarithmic loss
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma truncate (p : 0 < m) (l : m ≤ n) (z : 0 ≤ T)
    (h : ∀ {r : ℝ}, 0 < r →
      (∀ i, n-m ≤ i → i < n → ‖critical n c‖+r ≤ ‖critical i c‖) → r ≤ T) :
    ∃ i < n, n-i ≤ m ∧ ‖critical i c‖ ≤ ‖critical n c‖+T := by
  have K : (Finset.Ico (n-m) n).Nonempty :=
    ⟨n-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨i,e,v⟩ := Finset.exists_min_image _ (fun i ↦ ‖critical i c‖) K
  have d := Finset.mem_Ico.mp e
  refine ⟨i,d.2,by omega,?_⟩
  by_contra! f
  apply (h (r:=‖critical i c‖-‖critical n c‖) (by linarith only [z,f]) ?_).not_gt
  · linarith only [f]
  intro j u w
  rw [add_sub_cancel]
  exact v j (Finset.mem_Ico.mpr ⟨u,w⟩)

public theorem short (s : c ∉ attracting) (e : ‖c‖ ≤ 2) (b : 1 ≤ B) (h : Shielded c n B)
    (o : 16384 ≤ k) (l : j < n) (t : ‖critical j c‖ ≤ C*‖critical n c‖)
    (u : scaleCost*(C*‖critical n c‖)^2 ≤ 1/8) :
    ∃ i < n, n-i ≤ j+1 ∧ ‖critical i c‖ ≤ ‖critical n c‖ +
      Gap.price * (amplitude c n B * charge B C ‖critical n c‖^k) := by
  obtain ⟨sp,a,q⟩ := shield s b h
  obtain ⟨x,⟨m,y,X⟩,w⟩ := first_root s j
  have G := Gap.price_pos
  have V := one_pos.trans_le scale_one
  have D := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have Z := sp.distance _ (y.trans_lt l) _ X
  have K := w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) t _) V.le)
  have U := K.trans u
  have A := amplitude_pos s b n
  obtain ⟨J,H⟩ := charge_bound b D Z K U
  have L := sp.positive.trans_le Z
  have Q := Real.log_nonneg ((one_le_div L).mpr (by linarith only [U] : dist x c ≤ 3))
  have P := sp.positive
  apply truncate (by omega) (by omega) (by positivity)
  intro r d M
  apply (sp.isolated s e d (by omega) M o a q (by omega) X U).trans
  gcongr
  exact H

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
