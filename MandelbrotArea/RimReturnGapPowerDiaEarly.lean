module

public import MandelbrotArea.RimReturnGapPowerDiaCatalogue
public import MandelbrotArea.RimReturnGapSweepFinite
public import MandelbrotArea.RimReturnGapVisitPull
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Every assigned depth precedes the first smaller-scale visit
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

public lemma Window.focus (h : Window c 0 i m R δ g) (u : 0 < r)
    (b : ‖critical i c‖+r ≤ R) :
    Backward.Inverse c (critical i c) (critical (i-m) c) m r := by
  let φ := fun w ↦ coord 0 R (critical i c+(r:ℂ)*w)
  have p := h.chart.pos
  have a (z) (l : z ∈ Renorm.disk) : φ z ∈ Renorm.disk := by
    apply coord_inside p
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.le]
    linarith only [b,mul_lt_of_lt_one_right u (mem_ball_zero_iff.mp l)]
  refine ⟨g ∘ φ,⟨u,?_,?_⟩,?_⟩
  · intro z l
    have H : AnalyticAt ℂ φ z :=
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).sub analyticAt_const).div_const
    exact (h.chart.ana _ (a z l)).comp H
  · intro z l
    rw [comp_apply,h.chart.solves _ (a z l),show φ z = coord 0 R (critical i c+(r:ℂ)*z) by rfl,coord,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]
  rw [comp_apply,show φ 0 = coord 0 R (critical i c) by simp [φ],h.base]

public theorem first_visit (b : 1 ≤ B) (v : 1 ≤ C) (w : 1 ≤ K) :
    ∃ T : ℝ, K < T ∧ ∀ {c : ℂ} {n j i m : ℕ} {R δ : ℝ},
      InfiniteReturns c → Shielded c n B → i ≤ n →
      ‖critical i c‖ ≤ K*‖critical n c‖ → ‖critical j c‖ ≤ C*‖critical n c‖ →
      T*‖critical n c‖ ≤ R → Arrow c i m R δ → m ≤ j := by
  obtain ⟨α,a,t,F⟩ := Extension.base b
  obtain ⟨D,y,W⟩ := ContactsAtScale.disk_bound (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w (n:=2)) b)
    (show 1 ≤ C/α from (one_le_div a).mpr (t.trans v))
  have p := one_pos.trans_le w
  have q := one_pos.trans_le y
  refine ⟨(D+2)*K,by linarith only [p,mul_pos q p],?_⟩
  rintro c n j i m R δ s h u l e r ⟨m₀,g,Y,_⟩
  by_contra! z
  have X : ‖critical j c‖ ≤ C/α*‖critical i c‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_left e a.le,
      mul_le_mul_of_nonneg_left ((F s.exceptional_mem.2 h).earlier i u) (zero_le_one.trans v)]
  have V := norm_pos_iff.mpr (s.no_center i)
  have G : ‖critical i c‖+(D+1)*‖critical i c‖ ≤ R := by
    linarith only [r,mul_le_mul_of_nonneg_left l (show 0 ≤ D+2 by positivity)]
  have H := Y.focus (show 0 < (D+1)*‖critical i c‖ by positivity) G
  have M : Backward.Inverse c (critical i c) (critical (i-m) c) (i-(i-m))
      ((D+1)*‖critical i c‖) := by rwa [Nat.sub_sub_self m₀]
  have Z := W s.exceptional_mem.2 (Sweep.inherited h u l) (by omega : j < i-(i-m)) X M
  linarith only [Z,V]

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
