module

public import MandelbrotArea.RimReturnGapNearby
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
# Every bounded obstruction at a record gives a controlled landing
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

public lemma small_fraction (a : 0 < A) (k : 0 < K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 4096*η*(12*price*A)*K ≤ 1 := by
  have L := price_pos
  let C := 4096*(12*price*A)*K
  have p : 0 < C := by unfold C; positivity
  refine ⟨1/(1+C),by positivity,by rw [div_lt_one (by positivity)]; linarith only [p],?_⟩
  rw [show 4096*(1/(1+C))*(12*price*A)*K = C/(1+C) by unfold C;ring]
  rw [div_le_one (by positivity)]
  linarith

public lemma margin (s : NoShort c n) (h : Low c A n) (a : 0 < A)
    (p : 0 < η) (b : 4096*η*(12*price*A)*K ≤ 1)
    (l : m < n) (q : 0 < d) (t : ∀ i < n, d ≤ dist (critical i c) (critical n c))
    (v : dist (critical m c) (critical n c) = r) (w : r ≤ K*d) :
    ‖dyn c m‖ ≤ 8*K*‖dyn c n‖ ∧
      ∀ i < n, i ≠ m → 4096*η*r ≤ dist (critical i c) (critical m c) := by
  constructor
  · apply le_of_mul_le_mul_left _ q
    have J := segment_bound s l q (fun i u ↦ t _ (by omega)) zero_lt_one le_rfl
    rw [v] at J
    have d₀ := (t m l).trans_eq v
    linarith only [J,mul_le_mul_of_nonneg_right d₀ (norm_nonneg (dyn c n)),
      mul_le_mul_of_nonneg_right w (norm_nonneg (dyn c n))]
  intro i u e
  have Y := price_pos
  apply le_of_mul_le_mul_left _ (show 0 < 12*price*A by positivity)
  have H := low_spread s h t u l.le e
  linarith only [H,mul_le_mul_of_nonneg_right b q.le,
    mul_le_mul_of_nonneg_left w (show 0 ≤ 4096*η*(12*price*A) by positivity)]

public theorem blocked (s : NoShort c n) (h : Low c A n) (a : 0 < A) (k : 0 < K)
    (p : 0 < η) (j : η < 1) (b : 4096*η*(12*price*A)*K ≤ 1)
    (q : 0 < d) (t : ∀ i < n, d ≤ dist (critical i c) (critical n c))
    (u : ¬ Backward.Inverse c (critical n c) c n (K*d)) :
    ∃ m < n, ∃ L : ℝ, 0 < L ∧ ‖dyn c n‖*L^2 ≤ 64*A*K*d ∧
      Nearby c (n-m-1) L (9*(K/η^3)+16) (16*(1024*A/η)) (9*stretch (1-η)) := by
  obtain ⟨m,l,R,f,g,v,V,Q,w,t₀,e,Y,z⟩ := obstruction s (mul_pos k q) u
  obtain ⟨N,J⟩ := margin s h a p b l q t (stop_distance Q t₀ e) V
  have T := Y.pos
  obtain ⟨G,H,y⟩ := land (show 0 < 4096*η*(R*‖v‖) by positivity)
    (critical_eq m c).symm (fun i f ↦ J i (f.trans l) f.ne)
  obtain ⟨L,o,U,W⟩ := crossing_scale H y
  refine ⟨m,l,L,o,?_,nearby s p j l o rfl Y z Q w t₀ e H y J U W (h m l.le) N⟩
  have E := scale_upper T a W (h m l.le) j
  linarith only [E,mul_le_mul_of_nonneg_left V a.le]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
