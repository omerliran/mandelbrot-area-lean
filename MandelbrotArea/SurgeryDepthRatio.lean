module

public import MandelbrotArea.SurgeryDepthTransition
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Universal ratios over adjacent late blocks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Depth

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public lemma ratio (e : A * r = B * s * C) (a : 0 ≤ A) (b : 0 ≤ B)
    (p : 0 < P) (u : P/2 ≤ r) (v : r ≤ 2*P) (y : P/2 ≤ s) (q : s ≤ 2*P)
    (l : 0 ≤ t) (h : t/2 ≤ C) (m : C ≤ 2*t) :
    B*t ≤ 8*A ∧ A ≤ 8*(B*t) := by
  have j := mul_le_mul y h (by positivity) (by linarith only [p,y])
  have k := mul_le_mul q m (by linarith only [l,h]) (by positivity)
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [e,mul_le_mul_of_nonneg_left j b,mul_le_mul_of_nonneg_left v a]
  apply le_of_mul_le_mul_left _ p
  linarith only [e,mul_le_mul_of_nonneg_left k b,mul_le_mul_of_nonneg_left u a]

public theorem phase (d : ReturnJet.Phase c p n) (l : 1/32 ≤ ‖mulAt c p (n+1)‖)
    (v : 8 ≤ k*(1-‖mulAt c p (n+1)‖)) :
    let x := ‖dyn c ((n+1)*(4*k))‖ * ‖mulAt c p (n+1)‖^k
    let y := ‖dyn c ((n+1)*(5*k))‖
    x ≤ 8*y ∧ y ≤ 8*x := by
  obtain ⟨g,U,b⟩ := large d
  have t := pow_nonneg (norm_nonneg (mulAt c p (n+1))) k
  obtain ⟨u,q,r⟩ := range t (power (norm_nonneg _) v)
  rw [← pow_mul,mul_comm k] at u q r
  obtain ⟨h,j⟩ := b.location l u
  obtain ⟨m,p₀⟩ := b.location l q
  have e := Capture.phase d (i:=4*k) (by linarith only [u]) k
  have i : 0 < k := by
    by_contra! a
    rw [Nat.eq_zero_of_le_zero a,Nat.cast_zero,zero_mul] at v
    norm_num at v
  have y := relation c (show 0 < (n+1)*(4*k) by positivity) ((n+1)*k)
  rw [← Nat.mul_add,show 4*k+k=5*k by omega] at y
  have s := norm_sub_norm_le (Capture.derivative c ((n+1)*(4*k)) ((n+1)*k))
    (mulAt c p (n+1)^k)
  have z := norm_sub_norm_le (mulAt c p (n+1)^k)
    (Capture.derivative c ((n+1)*(4*k)) ((n+1)*k))
  rw [norm_pow] at s
  rw [norm_sub_rev,norm_pow] at z
  exact ratio y (norm_nonneg _) (norm_nonneg _) (by linarith only [b.pos,b.center l])
    h j m p₀ t (by linarith only [e,r,z]) (by linarith only [e,r,s,t])

end Depth

end
end MandelbrotArea.Periods.Surgery
