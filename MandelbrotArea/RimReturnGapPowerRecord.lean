module

public import MandelbrotArea.RimReturnGapPowerArithmetic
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
# Minimizing the cubic derivative cost over positions on an inverse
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

@[expose] public def cost (c x : ℂ) (L K : ℝ) (m i : ℕ) : ℝ :=
  1000*K*(i:ℝ)^3*‖dyn c i‖*L^2 + (m:ℝ)^3*dist (critical i c) x

public structure Record (c x : ℂ) (g : ℂ → ℂ) (k m n : ℕ) (L R K T ρ : ℝ) : Prop where
  scale : 0 < L
  returns : InfiniteReturns c
  chart : Expansion.Pullback c x m R g
  depth : 0 < m
  here : Carried c g m n
  top : n ≤ k+1
  large : 1 ≤ K
  bound : 1 ≤ T
  pos : 0 < ρ
  cap : 2*ρ ≤ 1
  width : 8*ρ*L^2 ≤ R
  close : dist x c ≤ T*L^2
  inner : dist (critical n c) x ≤ ρ*L^2/10^9
  low : 10^10*K*(n:ℝ)^3*‖dyn c n‖ ≤ ρ*(m:ℝ)^3
  cheaper : ∀ j ≤ n, Carried c g m j → cost c x L K m n ≤ cost c x L K m j

public theorem select (h : 0 < L) (s : InfiniteReturns c) (G : Expansion.Pullback c x m R g)
    (p : 0 < m) (Y : Carried c g m i) (u : i ≤ k+1) (v : 1 ≤ K) (t : 1 ≤ T)
    (a : 0 < ρ) (b : 2*ρ ≤ 1) (w : 8*ρ*L^2 ≤ R) (z : dist x c ≤ T*L^2)
    (e : critical i c = x) (d : 10^12*K*(i:ℝ)^3*‖dyn c i‖ ≤ ρ*(m:ℝ)^3) :
    ∃ n, Record c x g k m n L R K T ρ := by
  classical
  let I := (Finset.Iic i).filter (Carried c g m)
  have j : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,Y⟩
  obtain ⟨n,l,A⟩ := Finset.exists_min_image I (cost c x L K m) ⟨i,j⟩
  obtain ⟨q,r⟩ := Finset.mem_filter.mp l
  have o := Finset.mem_Iic.mp q
  have J := A i j
  unfold cost at J
  rw [e,dist_self,mul_zero,add_zero] at J
  refine ⟨n,h,s,G,p,r,o.trans u,v,t,a,b,w,z,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^3 by positivity)
    linarith only [J,mul_le_mul_of_nonneg_right d (sq_nonneg L),
      show 0 ≤ K*(n:ℝ)^3*‖dyn c n‖*L^2 by positivity,
      show 0 ≤ K*(i:ℝ)^3*‖dyn c i‖*L^2 by positivity]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos h)
    linarith only [J,mul_le_mul_of_nonneg_right d (sq_nonneg L),
      show 0 ≤ K*(i:ℝ)^3*‖dyn c i‖*L^2 by positivity,
      show 0 ≤ (m:ℝ)^3*dist (critical n c) x by positivity]
  intro l h Z
  exact A _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (h.trans o),Z⟩)

namespace Record
variable (M : Record c x g k m n L R K T ρ)
include M

public lemma index : 0 < n := M.depth.trans_le M.here.1

public lemma positive : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (no_short M.returns n).nonzero

public lemma small (q : (m:ℝ) ≤ β*n) :
    10^10*K*‖dyn c n‖ ≤ ρ*β^3 := by
  have i := M.index
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  linarith only [M.low,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) q 3) M.pos.le]

public lemma ratio (q : (m:ℝ) ≤ β*n) (l : j ≤ n) (b : Carried c g m j)
    (y : (j:ℝ) ≤ γ*n) (z : β^3*dist (critical j c) (critical n c) ≤ δ*K*‖dyn c n‖*L^2) :
    (1-δ/1000)*‖dyn c n‖ ≤ γ^3*‖dyn c j‖ := by
  have J := M.cheaper j l b
  unfold cost at J
  have H := M.scale
  have i := M.index
  have r := M.large
  apply le_of_mul_le_mul_right _ (show 0 < K*(n:ℝ)^3*L^2 by positivity)
  linarith only [J,
    mul_le_mul_of_nonneg_left (dist_triangle (critical j c) (critical n c) x)
      (show 0 ≤ (m:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) q 3)
      (dist_nonneg (x:=critical j c) (y:=critical n c)),
    mul_le_mul_of_nonneg_left z (show 0 ≤ (n:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) y 3)
      (show 0 ≤ K*‖dyn c j‖*L^2 by positivity)]

end Record

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
