module

public import MandelbrotArea.SurgeryFlightPressureExclude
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
# The open set away from the scaled postcritical values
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
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
variable {R₀ : ι → ℝ} {J : ℕ}

@[expose] public def Dry (c : ℂ) (k : ℕ) (z : ℂ) (r : ℝ) :=
  ∀ j ≤ k, r ≤ dist (critical j c/critical k c) z

@[expose] public def clear (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, Dry c (κ₀ i) z r}

public lemma Dry.shrink (h : Dry c k x r) (f : dist y x+s ≤ r) :
    Dry c k y s := by
  intro j m
  linarith only [f,h j m,dist_triangle (critical j c/critical k c) y x]

public lemma clear_open (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :
    IsOpen (clear l c κ₀) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r,t,q⟩
  refine ⟨r/2,half_pos t,?_⟩
  intro y f
  exact ⟨r/2,half_pos t,q.mono fun i w ↦ w.shrink (by linarith only [mem_ball.mp f])⟩

public lemma clear_origin (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) : (0:ℂ) ∈ clear l c κ₀ := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  have p := one_pos.trans_le a
  refine ⟨1/A,by positivity,Eventually.of_forall ?_⟩
  intro i j m
  have r := norm_pos_iff.mpr (s.no_center (κ₀ i))
  rw [dist_zero_right,norm_div,div_le_div_iff₀ p r,one_mul,mul_comm]
  exact (F s (h i) (le_refl _)).earlier j m

public lemma free_ring (b : 1 ≤ B) (t : 1 ≤ T) (r : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c x : ℂ} {k : ℕ},
      InfiniteReturns c → Shielded c k B → ‖x‖ ≤ T →
      ∃ y : ℂ, dist y x ≤ 2*R ∧ Dry c k y ε := by
  obtain ⟨ε,e,F⟩ := Sweep.hole b t r
  refine ⟨ε,e,?_⟩
  intro c x k s h u
  let a := critical k c
  have p : 0 < ‖a‖ := norm_pos_iff.mpr (s.no_center k)
  obtain ⟨d,⟨q,w⟩,L⟩ := F (x:=a*x) s h (by
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right u p.le)
  let y := x+(d/‖a‖:ℝ)
  have z : dist y x = d/‖a‖ := by
    unfold y
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ((mul_pos r p).le.trans q) p.le)]
  refine ⟨y,by rw [z,div_le_iff₀ p];exact w,?_⟩
  intro j m
  have f := L _ m
  have X : dist (critical j c) (a*x) = ‖a‖*dist (critical j c/a) x := by
    rw [dist_eq_norm,dist_eq_norm,← norm_mul,mul_sub,mul_div_cancel₀ _ (norm_pos_iff.mp p)]
  rw [X,show d = ‖a‖*dist y x by rw [z,mul_div_cancel₀ _ p.ne'],← mul_sub,abs_mul,
    abs_of_pos p,mul_comm ε] at f
  exact (le_of_lt (lt_of_mul_lt_mul_left f p.le)).trans (abs_dist_sub_le (critical j c/a) y x)

public lemma clear_dense (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) :
    Dense (clear (L:Filter ι) c κ₀) := by
  rw [dense_iff_inter_open]
  rintro D o ⟨x,m⟩
  obtain ⟨r,t,Q⟩ := Metric.isOpen_iff.mp o x m
  obtain ⟨ε,d,F⟩ := free_ring b (le_max_left 1 ‖x‖)
    (show 0 < r/4 by positivity)
  choose Y G using fun i ↦ F s (h i) (le_max_right 1 ‖x‖)
  obtain ⟨y,w⟩ := Univalent.cluster L Y (M:=‖x‖+2*(r/4)) (by
    intro i
    have j := (G i).1
    rw [dist_eq_norm] at j
    linarith only [j,norm_sub_norm_le (Y i) x])
  have y₀ : dist y x ≤ 2*(r/4) := le_of_tendsto
    (w.dist tendsto_const_nhds) (Eventually.of_forall fun i ↦ (G i).1)
  refine ⟨y,Q (mem_ball.mpr (by linarith only [t,y₀])),ε/2,half_pos d,?_⟩
  filter_upwards [w.eventually (ball_mem_nhds _ (half_pos d))] with i u
  exact (G i).2.shrink (by rw [dist_comm];linarith only [mem_ball.mp u])

@[expose] public def TestedOn (c : ℂ) (k : ℕ) (R : ℝ) (x : ℂ) :=
  1/R ≤ ‖x‖ ∧ ‖x‖ ≤ R ∧ Dry c k x (1/R)

public lemma eventual_test (p : 0 < ‖z‖) (u : z ∈ clear l c κ₀)
    (r : Tendsto R₀ l atTop) (i : Tendsto I q₀ l) (w : Tendsto W q₀ (𝓝 z)) :
    ∀ᶠ j in q₀, TestedOn c (κ₀ (I j)) (R₀ (I j)) (W j) := by
  obtain ⟨δ,d,A⟩ := u
  have R := r.comp i
  have X := tendsto_const_nhds.div_atTop R (a:=(1:ℝ))
  have M := w.norm
  filter_upwards [X.eventually_lt M p,M.eventually_lt_const (lt_add_one _),
    R.eventually (eventually_ge_atTop (‖z‖+1)),i.eventually A,
    w.eventually (ball_mem_nhds _ (half_pos d)),X.eventually_lt_const (half_pos d)]
    with j e g h t y q
  exact ⟨e.le,g.le.trans h,t.shrink (by
    change (1:ℝ)/R₀ (I j) < δ/2 at q
    linarith only [mem_ball.mp y,q])⟩

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
