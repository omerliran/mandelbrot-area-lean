module

public import MandelbrotArea.SurgeryPrefixCoverage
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
# Centers just outside an omitted disk retain the inward profile
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

public structure Eligible (c : ℂ) (n : ℕ) (H : ↑components) (d : ℝ) : Prop where
  outside : c ∉ attracting
  omitted : ∀ G : ↑components, period G ≤ n → d ≤ dist c (central G).val
  period_bound : period H ≤ n
  old : 10^34 ≤ times n H
  thin : (dist c (central H).val-d)*times n H ≤ Edge.radius H

public lemma eligible (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H) : Eligible c n H (dist c (central H).val) :=
  ⟨s,h.2,h.1,k,by simpa using (Edge.pos H).le⟩

namespace Eligible
variable (u₀ : Eligible c n H d)
include u₀

public lemma closest : d ≤ dist c (central H).val := u₀.omitted H u₀.period_bound

public lemma depth : dist c (central H).val - d ≤ Edge.radius H/4 := by
  linarith only [u₀.thin,Edge.pos H,mul_le_mul_of_nonneg_left u₀.old
    (sub_nonneg.mpr u₀.closest)]

public lemma near : 3 * dist c (central H).val ≤ 4*d := by
  have k := Edge.off u₀.outside H
  rw [dist_comm] at k
  linarith only [u₀.depth,k]

public lemma positive : 0 < d := by linarith only [u₀.near,center_dist_pos u₀.outside H]

public lemma impossible (p : 0 < T) (v : T ≤ reach n H) (k : Parabola.Step c H G T) : False := by
  have r := Edge.pos H
  have w := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (by norm_num : 0 ≤ (10:ℝ)^20)) (Nat.cast_nonneg (α:=ℝ) (period H))).trans
    (chosen u₀.period_bound).2
  have e := le_of_mul_le_mul_right (k.period_bound.trans w) r
  have y := u₀.omitted G (by exact_mod_cast e)
  have g : (Edge.radius H)^2 / (1024*T) ≤ dist c (central H).val-d := by
    linarith only [k.gain,y]
  rw [div_le_iff₀ (by positivity)] at g
  rw [reach] at v
  linarith only [g,sq_pos_of_pos r,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr u₀.closest),
    mul_le_mul_of_nonneg_right u₀.thin r.le]

public theorem disk (p : 0 < T) (v : T ≤ reach n H) :
    ∃ x : ℂ, dist c x = dist c (central H).val-T ∧ ball x (127*T/128) ⊆ H.val := by
  obtain ⟨x,_,e,w⟩ := (Parabola.alternative u₀.outside H p).resolve_right
    (fun ⟨_,y⟩ ↦ u₀.impossible p v y)
  exact ⟨x,e,w⟩

public lemma far : 2*offset H ≤ dist c (central H).val := by
  have p := offset_pos H
  have y : 2*offset H ≤ reach n H := by
    rw [offset,reach]
    linarith only [Edge.pos H,mul_le_mul_of_nonneg_right u₀.old (Edge.pos H).le]
  obtain ⟨x,e,_⟩ := u₀.disk (by positivity) y
  linarith only [e,dist_nonneg (x:=c) (y:=x)]

end Eligible

end Shell

end
end MandelbrotArea.Periods.Surgery
