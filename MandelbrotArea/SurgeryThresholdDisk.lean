module

public import MandelbrotArea.SurgeryThresholdLocation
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
# An attracting disk measured using any omitted-center radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Threshold

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


public lemma away (v : Schottky.clear c R n) (q : period H ≤ n) :
    R ≤ dist c (central H).val := by
  by_contra! k
  have p := period_pos H
  exact v (central H).val (by rwa [mem_ball,dist_comm]) (period H-1) (by omega)
    (central_hit H).hit

public lemma Located.separation (v : Located x i) (l : i ≤ n)
    (u : Schottky.clear c R n) (s : y ∉ attracting) :
    R ≤ dist c x + 100000000501 * dist x y := by
  obtain ⟨H,k,p⟩ := v y s
  linarith only [away u (k.trans l),p,dist_triangle c x y,dist_triangle c y (central H).val]

public theorem Located.disk (v : Located x i) (l : i ≤ n)
    (u : Schottky.clear c R n) (q : dist c x + 100000000501*r ≤ R) :
    ball x r ⊆ attracting := by
  intro y m
  by_contra s
  rw [mem_ball,dist_comm] at m
  linarith only [v.separation l u s,q,m]

public lemma subcomponent (a : x ∈ H.val) (u : ball x r ⊆ attracting) :
    ball x r ⊆ H.val := by
  by_cases p : 0 < r
  · obtain ⟨V,y,m⟩ := H
    obtain ⟨b,_,e⟩ := show ∃ b ∈ attracting, connectedComponentIn attracting b = V from
      ⟨y,m⟩
    change x ∈ V at a
    change ball x r ⊆ V
    rw [← e] at a ⊢
    rw [connectedComponentIn_eq a]
    exact (convex_ball x r).isPreconnected.subset_connectedComponentIn (mem_ball_self p) u
  exact fun _ w ↦ (p (dist_nonneg.trans_lt (mem_ball.mp w))).elim

public theorem component (d : DeepPoint x i) (v : Located x j) (l : j ≤ n)
    (u : Schottky.clear c R n) (q : dist c x + 100000000501*r ≤ R)
    (s : c ∉ attracting) :
    ∃ H : ↑components, ball x r ⊆ H.val ∧ period H ≤ i ∧
      dist x (central H).val ^ 2 * π ≤ volume.real H.val * Real.log (2*times i H) := by
  obtain ⟨H,h,a,e,_⟩ := d.locate s
  exact ⟨H,subcomponent h (v.disk l u q),a,e⟩

end Threshold

end
end MandelbrotArea.Periods.Surgery
