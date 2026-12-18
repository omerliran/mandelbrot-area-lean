module

public import MandelbrotArea.RimReturnBarrierArcs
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
# Precritical positions along slow returns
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

namespace Barrier

public lemma interior {s u : ℝ} (a : s ∈ Icc (0:ℝ) 1) (b : u ∈ Icc (0:ℝ) 1)
    (r : 0 < R) (h : ‖x-c‖ = R) (l : ε*R ≤ dist z c) (m : ε*R ≤ dist z x)
    (w : dist z (c + (x-c)*arc s u) < η*R) (k : 2*η ≤ ε) :
    ε/4 ≤ u ∧ ε/4 ≤ 1-u := by
  have f := dist_triangle z (c + (x-c)*arc s u) c
  have g := dist_triangle z (c + (x-c)*arc s u) x
  have A : dist (c + (x-c)*arc s u) c = R*‖arc s u‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,h]
  have B : dist (c + (x-c)*arc s u) x = R*‖arc s u-1‖ := by
    rw [dist_eq_norm,show c+(x-c)*arc s u-x = (x-c)*(arc s u-1) by ring,norm_mul,h]
  constructor
  · apply le_of_mul_le_mul_left _ r
    linarith only [f,A,l,w,mul_le_mul_of_nonneg_left (ends a b).1 r.le,
      mul_le_mul_of_nonneg_left k r.le]
  apply le_of_mul_le_mul_left _ r
  linarith only [g,B,m,w,mul_le_mul_of_nonneg_left (ends a b).2 r.le,
    mul_le_mul_of_nonneg_left k r.le]

public lemma spread {s t u v : ℝ} (a : s ∈ Icc (0:ℝ) 1) (b : u ∈ Icc (0:ℝ) 1)
    (a' : t ∈ Icc (0:ℝ) 1) (b' : v ∈ Icc (0:ℝ) 1)
    (r : 0 < R) (h : ‖x-c‖ = R) (l : ε*R ≤ dist z c) (m : ε*R ≤ dist z x)
    (w : dist z (c + (x-c)*arc s u) < η*R) (W : dist y (c + (x-c)*arc t v) < η*R)
    (e : 0 < ε) (k : 2*η ≤ ε) (d : 0 ≤ t-s) (q : 128*η ≤ (t-s)*ε^2) :
    2*η*R < dist z y := by
  obtain ⟨A,B⟩ := interior a b r h l m w k
  have V := mul_le_mul_of_nonneg_left (mul_le_mul A B (by positivity) b.1) d
  have J := apart (s:=s) a' b b'
  have E : 4*η ≤ dist (arc s u) (arc t v) := by linarith only [q,V,J]
  have g := dist_triangle (c+(x-c)*arc s u) z (c+(x-c)*arc t v)
  have f := dist_triangle z y (c+(x-c)*arc t v)
  rw [dist_comm _ z,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,h,← dist_eq_norm] at g
  linarith only [w,W,g,f,mul_le_mul_of_nonneg_left E r.le]

end Barrier

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
