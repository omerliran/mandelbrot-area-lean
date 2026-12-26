module

public import MandelbrotArea.ExpansionDomain
public import MandelbrotArea.FaberPullStretch
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform transfer of lifts across a connected target set

A disk missing the postcritical set supplies an inverse through each
specified lift. Uniform expansion makes the images of nearby targets
arbitrarily close in the same central component. Pointwise transfer
along the connected set followed by compactness gives a uniform result.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

variable {c p x y z w : ℂ} {d n : ℕ} {Z P B Γ K : Set ℂ} {R ε : ℝ}

/-- The inverse through the chosen point stays in its component.
The derivative threshold makes its central quarter move by less than ε. -/
private lemma shift_lift (rp : 0 < R) (ep : 0 < ε)
    (r : Expansion.Region c P) (a : ball y R ⊆ Z \ P) (e : (quad c)^[n] x = y)
    (m : x ∈ connectedComponentIn (((quad c)^[n]) ⁻¹' Z) 0)
    (far : R / ε < ‖mulAt c x n‖) (l : dist w y < R/4) :
    ∃ v ∈ connectedComponentIn (((quad c)^[n]) ⁻¹' Z) 0,
      (quad c)^[n] v = w ∧ dist x v < ε := by
  have miss : Expansion.misses c y R := fun j t ↦ (a t).2 (r.orbit j)
  obtain ⟨g,b,gx⟩ := Expansion.pullback rp miss e
  obtain ⟨u,up,uw,ud⟩ := Faber.Pull.from_frame (mem_ball.mpr
    (show dist w y < R by linarith))
  have um : u ∈ disk := mem_ball_zero_iff.mpr up
  refine ⟨g u,?_,(b.solves u um).trans uw,?_⟩
  · have sub : g '' disk ⊆ ((quad c)^[n]) ⁻¹' Z := by
      rintro _ ⟨t,mt,rfl⟩
      apply (show ball y R ⊆ Z from fun _ k ↦ (a k).1)
      rw [b.solves t mt,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg rp.le]
      exact mul_lt_of_lt_one_right rp (mem_ball_zero_iff.mp mt)
    rw [connectedComponentIn_eq m]
    exact ((convex_ball (0:ℂ) 1).isPreconnected.image g b.ana.continuousOn).subset_connectedComponentIn
      ⟨0,Charts.center_mem,gx⟩ sub ⟨u,um,rfl⟩
  · have slope := b.slope Charts.center_mem
    rw [gx] at slope
    have big : R < ε * ‖mulAt c x n‖ := (div_lt_iff₀' ep).mp far
    have small : ‖deriv g 0‖ < ε := by
      apply lt_of_mul_lt_mul_left _ (norm_nonneg (mulAt c x n))
      rwa [slope,mul_comm]
    have near : dist u 0 < 1/4 := by
      rw [dist_zero_right,ud,div_lt_iff₀ rp]
      linarith only [l]
    rw [← gx,dist_comm]
    apply lt_of_le_of_lt (Faber.Pull.forward_growth b.ana b.inj
      (show dist u 0 < 1/2 by linarith only [near]))
    linarith only [small,mul_le_mul_of_nonneg_left near.le (norm_nonneg (deriv g 0))]

private def close_lifts (c : ℂ) (d : ℕ) (Z K A : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ x ∈ connectedComponentIn (((quad c)^[d*n]) ⁻¹' Z) 0,
      (quad c)^[d*n] x ∈ A → ∃ y ∈ K, dist x y < ε

private lemma close_lifts.mono {V W : Set ℂ} (h : close_lifts c d Z K W) (s : V ⊆ W) :
    close_lifts c d Z K V :=
  fun ε ep ↦ (h ε ep).mono fun _ n x m v ↦ n x m (s v)

/-- One radius works for all error tolerances, and every target in
the smaller disk can serve as the source for transfer to the others. -/
private lemma local_transfer (mc : c ∈ M) (dp : 0 < d) (r : Expansion.Region c P)
    (u : IsOpen Z) (hy : y ∈ Z \ P) (K : Set ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ ball y ρ,
      close_lifts c d Z K {w} → close_lifts c d Z K (ball y ρ) := by
  obtain ⟨R,rp,a⟩ := Metric.isOpen_iff.mp (u.sdiff r.closed) y hy
  have miss : Expansion.misses c y R := fun j t ↦ (a t).2 (r.orbit j)
  have large := r.large mc hy.2
  have grow : Tendsto (fun n : ℕ ↦ d*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n dp) tendsto_id
  refine ⟨R/16,by positivity,?_⟩
  intro w hw ok ε ep
  have carry := Expansion.carry rp miss large (show 0 < (R/2)/(ε/2) by positivity)
  filter_upwards [grow.eventually carry,ok _ (half_pos ep)] with n hn close x hx hit
  have near := mem_ball.mp hit
  have sub : ball ((quad c)^[d*n] x) (R/2) ⊆ ball y R :=
    ball_subset_ball' (by linarith only [near,rp])
  have far := hn x (by linarith only [near,rp])
  have l : dist w ((quad c)^[d*n] x) < (R/2)/4 :=
    (dist_triangle_right _ _ y).trans_lt (by linarith only [near,mem_ball.mp hw])
  obtain ⟨v,m,e,t⟩ := shift_lift (half_pos rp) (half_pos ep) r (sub.trans a) rfl hx far l
  obtain ⟨z,hz,j⟩ := close v m e
  exact ⟨z,hz,(dist_triangle _ v _).trans_lt (by linarith only [t,j])⟩

/-- If lifts of one target in a preconnected set avoiding the postcritical set
belong to K, all lifts of any compact subset approach K uniformly. -/
public theorem transfer {c p : ℂ} {Z P B Γ K : Set ℂ} {d : ℕ}
    (mc : c ∈ M) (dp : 0 < d) (r : Expansion.Region c P)
    (u : IsOpen Z) (b : IsPreconnected B) (h : B ⊆ Z \ P) (m : p ∈ B)
    (t : IsCompact Γ) (s : Γ ⊆ B)
    (src : ∀ n : ℕ, ∀ x ∈ connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' Z) 0,
      ((quad c)^[d])^[n] x = p → x ∈ K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' Z) 0,
        ((quad c)^[d])^[n] x ∈ Γ → ∃ y ∈ K, dist x y < ε := by
  simp only [← iterate_mul] at src ⊢
  change close_lifts c d Z K Γ
  let Good (y : ℂ) := close_lifts c d Z K {y}
  have start : Good p := by
    intro ε ep
    exact Eventually.of_forall fun n x hx e ↦ ⟨x,src n x hx e,by rwa [dist_self]⟩
  have valid (z : ℂ) (hz : z ∈ B) : Good z := by
    refine b.induction₂' (fun x y ↦ Good x → Good y) ?_
      (fun _ _ _ _ _ _ a v ↦ v ∘ a) m hz start
    intro x hx
    obtain ⟨ρ,rp,g⟩ := local_transfer mc dp r u (h hx) K
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x rp)] with y hy
    exact ⟨fun a ↦ (g x (mem_ball_self rp) a).mono (singleton_subset_iff.mpr hy),
      fun v ↦ (g y hy v).mono (singleton_subset_iff.mpr (mem_ball_self rp))⟩
  refine t.induction_on (p := close_lifts c d Z K) ?_ (fun _ _ l f ↦ f.mono l) ?_ ?_
  · exact fun _ _ ↦ Eventually.of_forall fun _ _ _ e ↦ e.elim
  · intro V W a f ε ep
    filter_upwards [a ε ep,f ε ep] with n l o x hx e
    exact e.elim (l x hx) (o x hx)
  intro x hx
  obtain ⟨ρ,rp,g⟩ := local_transfer mc dp r u (h (s hx)) K
  exact ⟨ball x ρ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x rp),
    g x (mem_ball_self rp) (valid x (s hx))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
