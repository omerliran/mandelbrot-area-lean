module

public import MandelbrotArea.StationaryCenter
public import MandelbrotArea.StationaryLarge
public import MandelbrotArea.StationaryRoute
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A geometric alternative for the two-period inverse
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {r₀ : ℕ → ℝ} {h l : ℕ} {η : ℝ}

public lemma reach_label (hh : h < p) (hk : k < p) :
    ∃ j ≤ p, label p h j = k := by
  by_cases a : k ≤ h
  · refine ⟨h-k,by omega,?_⟩
    rw [label,show h+2*p-(h-k) = k+p+p by omega,Nat.add_mod_right,
      Nat.add_mod_right,Nat.mod_eq_of_lt hk]
  · refine ⟨h+p-k,by omega,?_⟩
    rw [label,show h+2*p-(h+p-k) = k+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hk]

/-- Replace the last part of a lift by a different inverse. The new
solution is based on the very same input disk as the original one. -/
public lemma splice (u : Inverse c m f g V) (op : IsOpen W) (sub : W ⊆ V)
    (d : j ≤ m) (pr : 0 < r) (v : Inverse c (m-j) (chart a r) G (ball y δ))
    (maps : MapsTo (coord a r ∘ node c m g j) W (ball y δ)) :
    let Y := G ∘ (coord a r ∘ node c m g j)
    Inverse c m f Y W ∧ EqOn (node c m g j) (node c m Y j) W := by
  let Y := G ∘ (coord a r ∘ node c m g j)
  have tail : EqOn (node c m g j) (node c m Y j) W := by
    intro w h
    change _ = point c (G ((coord a r ∘ node c m g j) w)) (m-j)
    rw [v.endpt _ (maps h),comp_apply,chart_coord _ _ pr]
  refine ⟨⟨op,u.inj.mono sub,?_,?_⟩,tail⟩
  · exact fun w hw ↦ (v.ana _ (maps hw)).comp
      ((coord_analytic _ _ _).comp (u.analytic j w (sub hw)))
  · intro w hw
    rw [← u.iterate d (sub hw),tail hw]
    unfold node point
    rw [← iterate_add_apply,Nat.add_sub_of_le d]
    rfl

local notation "I" => Icc (0:ℝ) 1

/-- Around a prescribed circle with a prescribed access segment, an
unclosed lift supplies a competing branch with uniform derivative and
position estimates at every depth. -/
public theorem alternative {γ σ : ℝ → ℂ}
    (cont : ContinuousOn γ I) (lap : ContinuousOn σ I)
    (inside : MapsTo γ (Ico 0 1) (ball 0 R)) (join : γ 1 = σ 0) (close : σ 1 = σ 0)
    (circle : BijOn σ (Ico 0 1) (sphere 0 R)) (big : 2 ≤ R)
    (pos : 0 < η) (small : η ≤ 1/65536) (low : η ≤ ‖γ 0‖) (high : ‖γ 0‖ ≤ 2*η)
    (dp : 0 < δ) (ds : δ ≤ 1) :
    ∃ D : ℝ, 8 ≤ D ∧ ∀ {c z : ℂ} {p h k : ℕ} {r : ℕ → ℝ} {g : ℂ → ℂ},
      ExactMark c z p → 1 ≤ ‖mulAt c z p‖ → ‖mulAt c z p‖ ≤ 2 →
      (∀ i < p, r i = r 0 * ‖mulAt c z i‖) → Frame c z p r → h < p → k < p →
      Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)) →
      g 0 = point c z h →
      (∀ t ∈ I, ∀ i < 2*p, critical i c ∉ chart (point c z k) (r k) '' ball (γ t) δ) →
      (∀ t ∈ I, ∀ i < 2*p, critical i c ∉ chart (point c z k) (r k) '' ball (σ t) δ) →
      InjOn ((quad c)^[p]) (ball (point c z h) (R * r h / 16)) ∨
        ∃ (w : ℂ) (G : ℂ → ℂ), η/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 32*η ∧
          Inverse c (2*p) (chart (point c z h) (r h)) G (ball w (η*δ/256)) ∧
          G w ≠ g w ∧ Centered c z p h (2*p) r G w D := by
  obtain ⟨C,pc,travel⟩ := route cont lap dp
  refine ⟨72*C,by linarith,?_⟩
  intro c z p h k r g e lo hi s fr hh hk u base clear clear'
  obtain ⟨j,hj,lab⟩ := reach_label hh hk
  obtain ⟨w,eq,l,b,maps,_⟩ := access_point e lo hi s fr hh u base hk hj lab pos small low high dp ds
  have pr := (fr k hk).1
  let A := chart (point c z k) (r k)
  let B := ball w (η*δ/256)
  have wp : w ∈ B := mem_ball_self (by positivity)
  have m : B ⊆ ball (0:ℂ) (1/16) := ball_subset_ball' (by
    rw [dist_zero_right]
    linarith [mul_le_mul_of_nonneg_left ds pos.le])
  have ws : ‖w‖ ≤ 1/1024 := by linarith
  let d := 2*p-j
  have le : d ≤ 2*p := Nat.sub_le _ _
  have beginAt : point c (g w) d = A (γ 0) := by
    rw [← eq,access,comp_apply]
    exact (chart_coord _ _ pr).symm
  have through (t) (ht : t ∈ I) (i) (l : i < d) := clear t ht i (l.trans_le le)
  have around (t) (ht : t ∈ I) (i) (l : i < d) := clear' t ht i (l.trans_le le)
  have rpos : 0 < R := by linarith
  rcases circuit rpos pr cont lap inside join close circle
      (fun i l ↦ by
        rintro ⟨t,ht,tv⟩
        exact through t ht i l ⟨γ t,mem_ball_self dp,tv⟩)
      (fun i l ↦ by
        rintro ⟨t,ht,tv⟩
        exact around t ht i l ⟨σ t,mem_ball_self dp,tv⟩)
      beginAt with ⟨G,v,last⟩|⟨x,y,z',X,Y,Z,x0,y0,z1,diff⟩
  · exact Or.inl (large e lo hi s fr hh u base hk hj lab big ws v (by rw [eq,last]))
  right
  have t0 : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  obtain ⟨H,uH,hH⟩ := chart_lift pr (through 0 t0) (mem_ball_self dp) (Z.2 0 t0)
  let G := H ∘ access c z p k j r g
  have val : G w = z' 0 := by rw [show G w = H (access c z p k j r g w) from rfl,eq,hH]
  have lev : j ≤ 2*p := by omega
  obtain ⟨v,matchAt⟩ := splice u isOpen_ball m lev pr uH maps
  refine ⟨w,G,l,b,v,val.trans_ne diff,?_⟩
  apply (principal_centered e lo hi s fr hh u base ws).transport fr hh
    u v (m wp) wp lev (matchAt wp) pc
  intro i ip
  have a := travel pr through around X Y Z y0 z1 i ip
  rw [x0,← val,← lab] at a
  exact a

end
end MandelbrotArea.Periods.Stationary
