module

public import MandelbrotArea.SurgeryFlightPressureFamily
public import MandelbrotArea.SlitCompactness
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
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
# Compactness of normalized inverse branches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

namespace Family

public lemma equi (h : Family G K) (p : 0 < d)
    (m : ‖x‖+2*d ≤ 1) (q : y ∈ ball x d) :
    dist (G y) (G x) ≤ (2*(K+K/d^2)/d)*dist y x := by
  have s : ball x d ⊆ ball (0:ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right];linarith only [m,p])
  have t : MapsTo G (ball x d) (closedBall (G x) (2*(K+K/d^2))) := by
    intro z k
    have g : ‖z‖+d ≤ 1 := by
      have v := norm_sub_norm_le z x
      rw [← dist_eq_norm] at v
      linarith only [v,mem_ball.mp k,m]
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith only [h.bounded p g,h.bounded p (show ‖x‖+d ≤ 1 by linarith only [m,p])])
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (h.analytic.mono s).differentiableOn t q

public lemma uniform [l.NeBot] (h : ∀ i, Family (Y i) K)
    (t : ∀ z, ‖z‖ < 1 → Tendsto (fun i ↦ Y i z) l (𝓝 (G z))) :
    TendstoLocallyUniformlyOn Y G l (ball 0 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε p x v
  let d := (1-‖x‖)/2
  let W := 2*(K+K/d^2)/d
  have a : 0 < d := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp v))
  have r : ‖x‖+2*d ≤ 1 := by unfold d;linarith
  have s : ball x d ⊆ ball (0:ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right];linarith only [r,a])
  have q : 0 < ε/4 := by positivity
  have m : ∀ᶠ y in 𝓝 x, W * dist y x < ε/4 :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt
      (gt_mem_nhds (by simpa using q : W * dist x x < ε/4))
  refine ⟨ball x d ∩ {y | W*dist y x < ε/4},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ a) m),?_⟩
  have j := t x (mem_ball_zero_iff.mp v)
  filter_upwards [Metric.tendsto_nhds.mp j _ q] with i e
  intro y k
  have w (i) : dist (Y i y) (Y i x) ≤ ε/4 :=
    ((h i).equi a r k.1).trans (le_of_lt k.2)
  have c : dist (G y) (G x) ≤ ε/4 := le_of_tendsto
    ((t y (mem_ball_zero_iff.mp (s k.1))).dist j) (Eventually.of_forall w)
  linarith [dist_triangle (G y) (G x) (Y i y),dist_triangle (G x) (Y i x) (Y i y),
    dist_comm (G x) (Y i x),dist_comm (Y i x) (Y i y),w i]

end Family

@[expose] public def Regular (l : Filter ι) (Y : ι → ℂ → ℂ) (G : ℂ → ℂ) (x : ℂ) : Prop :=
  Tendsto (fun p : ι × ℂ ↦ Y p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (G x))

public lemma regular (t : TendstoLocallyUniformlyOn Y G l D)
    (a : AnalyticOnNhd ℂ G D) (o : IsOpen D) (m : x ∈ D) : Regular l Y G x := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε p
  have v := half_pos p
  obtain ⟨s,j,k⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp t (ε/2) v x m
  rw [nhdsWithin_eq_nhds.mpr (o.mem_nhds m)] at j
  have g := (a x m).continuousAt
  filter_upwards [tendsto_fst.eventually k,tendsto_snd.eventually j,
      tendsto_snd.eventually (g (ball_mem_nhds _ v))] with q u d h
  have w := u _ d
  have b : dist (G q.2) (G x) < ε/2 := mem_ball.mp h
  linarith only [dist_triangle (Y q.1 q.2) (G q.2) (G x),dist_comm (G q.2) (Y q.1 q.2),w,b]

public lemma Regular.comp {ξ : Type} {p : Filter ξ} {I : ξ → ι} {Z : ξ → ℂ}
    (h : Regular l Y G x) (i : Tendsto I p l) (v : Tendsto Z p (𝓝 x)) :
    Tendsto (fun a ↦ Y (I a) (Z a)) p (𝓝 (G x)) :=
  Tendsto.comp h (i.prodMk v)

public theorem Family.compact (L : Ultrafilter ι) (h : ∀ i, Family (Y i) K) :
    ∃ G : ℂ → ℂ, Family G K ∧
      ∀ z, ‖z‖ < 1 →
        Regular (L:Filter ι) Y G z ∧ Regular (L:Filter ι) (deriv ∘ Y) (deriv G) z := by
  have f (z : ℂ) : ∃ y, ‖z‖ < 1 → Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 y) := by
    by_cases p : ‖z‖ < 1
    · obtain ⟨x,d⟩ := Univalent.cluster L (fun i ↦ Y i z)
        (fun i ↦ (h i).bounded (sub_pos.mpr p) (by linarith))
      exact ⟨x,fun _ ↦ d⟩
    exact ⟨0,fun t ↦ (p t).elim⟩
  choose G q using f
  have v := uniform h q
  have a := Eventually.of_forall (f:=(L:Filter ι)) fun i ↦ (h i).analytic.differentiableOn
  have e := (v.differentiableOn a isOpen_ball).analyticOnNhd isOpen_ball
  have d := v.deriv a isOpen_ball
  have t := (d.tendsto_at (mem_ball_self (by norm_num))).norm
  refine ⟨G,⟨e,?_,le_of_tendsto (q 0 (by simp)).norm (Eventually.of_forall fun i ↦ (h i).base),
      le_of_tendsto t (Eventually.of_forall fun i ↦ (h i).upper),
      ge_of_tendsto (t.const_mul K) (Eventually.of_forall fun i ↦ (h i).lower)⟩,
    fun z m ↦ ⟨regular v e isOpen_ball (mem_ball_zero_iff.mpr m),
      regular d e.deriv isOpen_ball (mem_ball_zero_iff.mpr m)⟩⟩
  intro x j y k g
  by_contra ne
  have m := mem_ball_zero_iff.mp j
  have n := mem_ball_zero_iff.mp k
  let ρ := min (1-‖x‖) (dist y x)
  have p : 0 < ρ := lt_min (sub_pos.mpr m) (dist_pos.mpr (Ne.symm ne))
  have w : ρ*(1-‖x‖) ≤ 32*K*dist (G y) (G x) := ge_of_tendsto
    (((q y n).dist (q x m)).const_mul (32*K)) (Eventually.of_forall fun i ↦
      (h i).protect m n (by unfold ρ;linarith only [min_le_left (1-‖x‖) (dist y x)]) (min_le_right _ _))
  rw [g,dist_self,mul_zero] at w
  exact (mul_pos p (sub_pos.mpr m)).not_ge w

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
