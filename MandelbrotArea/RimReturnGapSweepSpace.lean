module

public import MandelbrotArea.RimReturnGapSweepRefine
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
# Separation under the quadratic map in a small angular region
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

public lemma distance (z w c : ℂ) :
    dist (quad c z) (quad c w) = ‖z+w‖*dist z w := by
  rw [quad,quad,dist_eq_norm,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul,dist_eq_norm]

public lemma near (t : 1 ≤ T) (p : 0 < L) (a : 0 < α)
    (b : θ ≤ α/256) (d : dist z w ≤ α/(256*T)*L)
    (i : ‖z‖ ≤ T*L) (j : ‖w‖ ≤ T*L)
    (e : dist x (quad c z) ≤ θ*L^2) (f : dist y (quad c w) ≤ θ*L^2) :
    dist x y ≤ α*L^2/32 := by
  have D := mul_le_mul (show ‖z+w‖ ≤ 2*T*L by linarith only [norm_add_le z w,i,j])
    d dist_nonneg (by positivity)
  rw [← distance z w c] at D
  rw [show 2*T*L*(α/(256*T)*L)=α/128*L^2 by field_simp;norm_num] at D
  linarith only [dist_triangle x (quad c z) y,
    dist_triangle_right (quad c z) y (quad c w),D,e,f,
    mul_le_mul_of_nonneg_right b (sq_nonneg L),mul_pos a (sq_pos_of_pos p)]

public lemma far (p : 0 < L) (i : L ≤ ‖z‖) (j : dist z w ≤ L) (v : α ≤ 1)
    (o : 0 < d) (b : θ ≤ d/16) (a : d*L ≤ dist z w+2*θ*L)
    (e : dist x (quad c z) ≤ θ*L^2) (f : dist y (quad c w) ≤ θ*L^2) :
    d/2*(α*L^2) ≤ dist x y := by
  have G : L ≤ ‖z+w‖ := by
    have r := norm_add_le (z+w) (z-w)
    rw [show z+w+(z-w)=2*z by ring,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,
      ← dist_eq_norm] at r
    linarith only [r,i,j]
  have D := mul_le_mul_of_nonneg_right G (dist_nonneg (x:=z) (y:=w))
  rw [← distance z w c] at D
  linarith only [dist_triangle (quad c z) x (quad c w),
    dist_triangle x y (quad c w),dist_comm x (quad c z),D,e,f,
    mul_le_mul_of_nonneg_right a p.le,mul_le_mul_of_nonneg_right b (sq_nonneg L),
    mul_le_mul_of_nonneg_right v (show 0 ≤ d*L^2 by positivity),
    show 0 ≤ d*L^2 by positivity]

public lemma bound (j : ‖z‖ ≤ T*L) :
    dist (quad c z) c ≤ T^2*L^2 := by
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) j 2

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
