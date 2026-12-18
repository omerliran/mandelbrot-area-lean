module

public import MandelbrotArea.JuliaAnnuli
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Compatible windows near the preperiodic and periodic points

Parameters in the neighborhood need not themselves have finite
critical orbits. Only the base parameter enters the projection,
the inverse branches and the relation on the punctured set.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}

public structure Windows (c c' z p : ℂ) (i n : ℕ) (G H : ℂ → ℂ) (R a b : ℝ) : Prop where
  base : Window c z p G H R
  outer_pos : 0 < a
  inner_pos : 0 < b
  inner_lt : 2*b < R/2
  away : ∀ x ∈ body c', a ≤ dist x z → retract c x ≠ z
  enter : ∀ x ∈ closedBall z (2*a),
    dist (point c' x i) p < R/2 ∧ point c' (quad c' x) n ≠ quad c' x
  overlap : ∀ x ∈ body c', x ∈ band z a (2*a) →
    2*b < dist (point c' x i) p ∧
      Link c {z}ᶜ (retract c x) (H (retract c (point c' x i)))
  step : ∀ x ∈ closedBall p (2*b), dist (point c' x n) p < R/2
  expands : ∀ x ∈ ball p (2*b), ∀ y ∈ ball p (2*b),
    4*dist x y ≤ dist (point c' x n) (point c' y n)
  exit : ∀ x ∈ body c', x ∈ band p b (R/2) → retract c x ∈ punct p R
  adjacent : ∀ x ∈ body c', x ∈ band p b (2*b) →
    2*b < dist (point c' x n) p ∧
      Link c (punct p R) (retract c x) (G (retract c (point c' x n)))

public lemma Data.inner (d : Data c z p i n) (h : c ∈ M) (f : Inverse c p p n G)
    (r : 0 < R) (l : 0 < B) :
    ∃ b : ℝ, 0 < b ∧ 2*b < B ∧
      (∀ x ∈ closedBall p (2*b), Valid c n G x) ∧
      ∀ᶠ w in 𝓝 c, (∀ x ∈ closedBall p (2*b), dist (point w x n) p < R) ∧
        dist (point w p n) p < b := by
  have t := (point_continuous n).tendsto (c,p)
  change Tendsto _ _ (𝓝 (point c p n)) at t
  rw [d.returns] at t
  obtain ⟨b,v,q,a⟩ := local_ball
    (P:=fun w x ↦ Valid c n G x ∧ dist (point w x n) p < R)
    (((continuous_snd.tendsto (c,p)).eventually (f.valid h d.returns)).and
      (t.eventually (isOpen_ball.eventually_mem (mem_ball_self r)))) l
  have k : Tendsto (fun w ↦ point w p n) (𝓝 c) (𝓝 p) :=
    t.comp (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨b,v,q,fun x m ↦ (a.self_of_nhds x m).1,?_⟩
  filter_upwards [a,k (ball_mem_nhds _ v)] with w u m using ⟨fun x r ↦ (u _ r).2,m⟩

public theorem Data.windows (d : Data c z p i n) (h : Recurrence.Nonrecurrent c)
    (l : 0 < B) :
    ∃ G H R a b, 2*a < B ∧ ∀ᶠ w in 𝓝 c, Windows c w z p i n G H R a b := by
  obtain ⟨L,t,A⟩ := d.expands
  obtain ⟨G,H,g,f⟩ := d.charts
  obtain ⟨R,M⟩ := window h.mem g f t A.self_of_nhds
  have u := half_pos M.pos
  obtain ⟨a,o,v,D,F⟩ := d.outer h.mem f u l
  obtain ⟨r,s,P⟩ := gap f o D
  obtain ⟨b,k,j,Q,C⟩ := d.inner h.mem g u (lt_min t (lt_min u s))
  obtain ⟨J,J',J''⟩ := show 2*b < L ∧ 2*b < R/2 ∧ 2*b < r by
    simpa only [lt_min_iff] using j
  have Z : {x | a ≤ dist x z} ⊆ ({z}:Set ℂ)ᶜ := by
    rintro x m v
    exact (o.trans_le m).ne (dist_eq_zero.mpr v).symm
  have X := retract_punct h isClosed_singleton.isOpen_compl
    (isClosed_le continuous_const (continuous_id.dist continuous_const)) Z
  have Y := seam h isClosed_singleton.isOpen_compl (band_closed z a (2*a))
    (fun _ m ↦ Z m.1) (H:=H) (i:=i) (fun _ m ↦ D _ m.2)
  have E : band p b (R/2) ⊆ punct p R := fun x m ↦
    ⟨m.2.trans_lt (half_lt_self M.pos),fun r ↦ (k.trans_le m.1).ne (dist_eq_zero.mpr r).symm⟩
  have W := retract_punct h (punct_open _ _) (band_closed _ _ _) E
  have N := seam h (punct_open _ _) (band_closed p b (2*b))
    (fun _ m ↦ E ⟨m.1,m.2.trans J'.le⟩) (H:=G) (i:=n) (fun _ m ↦ Q _ m.2)
  refine ⟨G,H,R,a,b,v,?_⟩
  filter_upwards [A,F,P,C,X,Y,W,N] with w α β γ τ χ η ω ν
  refine ⟨M,o,k,J',χ,β,fun x m t ↦ ⟨J''.trans (γ x t),η x m t⟩,τ.1,
    fun x m y a ↦ α _ (ball_subset_ball J.le m) _ (ball_subset_ball J.le a),ω,?_⟩
  intro x m q
  have d := α _ (mem_ball.mpr (q.2.trans_lt J)) _ (mem_ball_self t)
  have L := d.trans (dist_triangle _ p _)
  rw [dist_comm p (point w p n)] at L
  exact ⟨by linarith [τ.2,q.1],ν x m q⟩

end
end MandelbrotArea.Periods.Renorm.Julia
