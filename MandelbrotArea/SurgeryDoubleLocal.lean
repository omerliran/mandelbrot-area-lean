module

public import MandelbrotArea.SurgeryDoubleLocation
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
# All effects from farther components are paid by a local center sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}

open Crowd
variable {H : ↑components} {D : ℝ}


@[expose] public def nearby (c : ℂ) (n : ℕ) (L D : ℝ) :=
  Circuit.near c n (100000000500*(L*D))

public lemma count (u : c ∉ attracting) (l : 4 ≤ L) (p : 0 < D)
    (h : period H ≤ n) (a : dist c (central H).val = D)
    (v : total c n D (nearby c n L D) ≤ B)
    (w : ‖z‖ < 1) (q : dist (Dirichlet.g G z) c ≤ L*D) :
    times n G * (1-‖z‖) ≤ 2*L*(10^14*B) := by
  have r : 0 < L*D := mul_pos (by linarith only [l]) p
  obtain ⟨F,e,k⟩ := absolute u r w q
  have f : period F ≤ n := (e.earliest H
    (by linarith only [p,a,mul_le_mul_of_nonneg_right l p.le])).trans h
  have y := mul_le_mul_of_nonneg_right
    ((Approach.period_upper n G).trans (Approach.period_lower f).le) (sub_nonneg.mpr w.le)
  have i : times n G*(1-‖z‖) ≤ 914*times n F := by
    apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
    linarith only [y,mul_le_mul_of_nonneg_left k (times_nonneg n F)]
  have b : F ∈ nearby c n L D := Circuit.mem_near.mpr ⟨f,by linarith only [e.near]⟩
  have j := (charge_le p.le b).trans v
  have U := times_le (G:=F) (n:=n) (L:=100000000500*L) u p
    (by linarith only [e.near])
  have P : 0 < 1+100000000500*L := by linarith only [l]
  have J := U.trans (mul_le_mul_of_nonneg_left j P.le)
  have B₀ := (charge_nonneg c n p.le F).trans j
  linarith only [i,J,B₀,mul_le_mul_of_nonneg_right l B₀]

public theorem geometry (u : c ∉ attracting) (l : 4 ≤ L) (p : 0 < D) (b : 1 ≤ B)
    (h : period H ≤ n) (a : dist c (central H).val = D)
    (v : total c n D (nearby c n L D) ≤ B) :
    Geometry c n D L (10^14*B) := by
  have k : 0 < L*D := mul_pos (by linarith only [l]) p
  have y : Circuit.near c n (2*(L*D)) ⊆ nearby c n L D := by
    intro V t
    obtain ⟨j,s⟩ := Circuit.mem_near.mp t
    exact Circuit.mem_near.mpr ⟨j,by linarith only [s,k]⟩
  have r : total c n D (Circuit.near c n (2*(L*D))) ≤ total c n D (nearby c n L D) :=
    Finset.sum_le_sum_of_subset_of_nonneg y (fun V _ _ ↦ charge_nonneg _ _ p.le V)
  exact ⟨p,l,by linarith only [b],by linarith only [b,r,v],
    fun _ _ _ _ w q ↦ count u l p h a v w q⟩

end Double

end
end MandelbrotArea.Periods.Surgery
