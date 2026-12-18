module

public import MandelbrotArea.RimReturnGapDepth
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
# A return at which a univalent chart reaches a central landing disk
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

/-- The chart starts over the critical value and carries the entire
orbit beyond the return. An interior point reaches a central disk,
whose pullback then joins the chart to a preimage of zero. -/
public structure Guided (c : ℂ) (n k : ℕ) (L η : ℝ) : Prop where
  short : k < n
  pos : 0 < L
  small : 0 < η
  one : η < 1
  earlier : ∀ i ≤ k, L ≤ ‖critical i c‖
  lower : η^3 ≤ 256 * ‖dyn c (k+1)‖
  chart : ∃ d f, Expansion.Pullback c (critical n c) n d f ∧ f 0 = c ∧
    L^2 ≤ ‖deriv f 0‖ ∧ 8*η*‖deriv f 0‖ ≤ L^2 ∧
      ∃ u ∈ disk, ‖u‖ = 1-η ∧ ‖(quad c)^[k] (f u)‖ ≤ L/4

public theorem guided (s : NoShort c n) (h : Low c A n)
    (p : 1 ≤ A) (t : 0 < η) (r : η < 1)
    (a : 16384*η*A ≤ 1) (b : 8192*A*(64*η*A) ≤ 1)
    (l : m < n) (j : d = R*‖v‖)
    (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Expansion.Pullback c (critical n c) m R g) (w : g 0 = critical (n-m) c)
    (v₀ : v ∈ disk) (e : g v = c) :
    ∃ L : ℝ, Guided c n (n-m-1) L η := by
  have U := (stop_distance Q v₀ e).trans j.symm
  have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
    have W := slope_compare s ⟨f,Y,z⟩ l one_pos le_rfl (by rw [U];simp)
    norm_num at W
    exact W
  obtain ⟨G,H,q⟩ := room Y z h l.le t a
  obtain ⟨L,o,V,W⟩ := crossing_scale H q
  have J := small_scale Y z h l.le p b W
  obtain ⟨u,M,F,x,X,T,P⟩ := slide t r l Y z Q w v₀ e j H q
  have Z : n-m-1+1=n-m := by omega
  have S := cross_slope s l.le Y z H q M F X T P N
  rw [← Z,iterate_succ_apply'] at P
  refine ⟨L,by omega,o,t,r,?_,by rwa [Z],d,f,Y,z,?_,?_,u,M,F,
    (crossing_size H q o V T P).2⟩
  · intro i k
    have K := copy_clear Y z p h (i:=m) (j:=i) (by omega) N
    exact le_of_sq_le_sq (le_of_mul_le_mul_left (J.trans K)
      (by have := one_pos.trans_le p; positivity)) (norm_nonneg _)
  · linarith only [J,mul_le_mul_of_nonneg_right p (sq_nonneg L),sq_nonneg L]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr s.nonzero)
  have E := congrArg (fun x : ℝ ↦ η*x) (chart_size Y z)
  linarith only [E,W,mul_le_mul_of_nonneg_right N (sq_nonneg L)]

public theorem guided_record (s : NoShort c n) (h : Low c A n)
    (i : 0 < n) (p : 1 ≤ A) (t : 0 < η) (r : η < 1)
    (a : 16384*η*A ≤ 1) (b : 8192*A*(64*η*A) ≤ 1) :
    ∃ k L, Guided c n k L η := by
  let R := 4*‖c‖*‖dyn c n‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical n c) c n R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope i
    linarith only [Z]
  obtain ⟨m,l,D,f,g,v,_,Q,w,q,e,Y,z⟩ := obstruction s p₀ F
  exact ⟨_,guided s h p t r a b l rfl Y z Q w q e⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
