module

public import MandelbrotArea.SurgeryDoubleCharge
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
# A single comparison disk shared by every nearby center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}

@[expose] public def disk (c : ℂ) (n : ℕ) (R : ℝ) := Circuit.near c n (8*R)
@[expose] public def cost (c : ℂ) (C : ℝ) (n : ℕ) (R : ℝ) :=
  max (max 1 (Real.log (((n:ℝ)+1)^3*C))) (total c n R (Double.nearby c n 4 R))

public lemma cost_one (c : ℂ) (C : ℝ) (n : ℕ) (R : ℝ) : 1 ≤ cost c C n R :=
  (le_max_left _ _).trans (le_max_left _ _)

public lemma cost_log (c : ℂ) (C : ℝ) (n : ℕ) (R : ℝ) :
    Real.log (((n:ℝ)+1)^3*C) ≤ cost c C n R :=
  (le_max_right _ _).trans (le_max_left _ _)

public lemma geometry (u : c ∉ attracting) (p : 0 < R)
    (h : period H ≤ n) (a : dist c (central H).val ≤ R) (B₀ : cost c C n R ≤ B) :
    Geometry c n R 4 (10^14*B) := by
  have b := (cost_one _ _ _ _).trans B₀
  have v : total c n R (Double.nearby c n 4 R) ≤ B := (le_max_right _ _).trans B₀
  have y : Circuit.near c n (2*(4*R)) ⊆ Double.nearby c n 4 R := by
    intro V t
    obtain ⟨j,s⟩ := Circuit.mem_near.mp t
    exact Circuit.mem_near.mpr ⟨j,by linarith only [s,p]⟩
  have r : total c n R (Circuit.near c n (2*(4*R))) ≤ total c n R (Double.nearby c n 4 R) :=
    Finset.sum_le_sum_of_subset_of_nonneg y (fun V _ _ ↦ charge_nonneg _ _ p.le V)
  refine ⟨p,le_rfl,by linarith only [b],by linarith only [b,r,v],?_⟩
  intro G _ _ z w q
  obtain ⟨F,e,k⟩ := Double.absolute u (by positivity : 0 < 4*R) w q
  have f : period F ≤ n := (e.earliest H (by linarith only [a,p])).trans h
  have t := mul_le_mul_of_nonneg_right
    ((Approach.period_upper n G).trans (Approach.period_lower f).le) (sub_nonneg.mpr w.le)
  have i : times n G*(1-‖z‖) ≤ 914*times n F := by
    apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
    linarith only [t,mul_le_mul_of_nonneg_left k (times_nonneg n F)]
  have g : F ∈ Double.nearby c n 4 R := Circuit.mem_near.mpr ⟨f,by linarith only [e.near]⟩
  have j := (charge_le p.le g).trans v
  have U := times_le (G:=F) (n:=n) (L:=400000002000) u p (by linarith only [e.near])
  linarith only [i,U,j,b]

end Layer

end
end MandelbrotArea.Periods.Surgery
