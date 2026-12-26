module

public import MandelbrotArea.StationaryTransport
public import MandelbrotArea.StationaryLift
public import MandelbrotArea.StationaryPrincipal

/-!
# Motion of one inverse node along a path

Local avoidance in the input chart gives an inverse through a prescribed
preimage. On any subinterval staying in the disk, uniqueness identifies
that inverse with the given lift. Thus the same path estimate works at
every depth and every positive input scale.
-/

open Set Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {a c w x y z : ℂ} {m : ℕ} {r δ : ℝ} {g : ℂ → ℂ} {V : Set ℂ}

/-- An input disk becomes a disk scaled by the chart radius. -/
public lemma chart_image_ball (a z : ℂ) (δ : ℝ) (p : 0 < r) :
    chart a r '' ball z δ = ball (chart a r z) (r * δ) := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [mem_ball, chart_dist _ _ _ p]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hv) p
  intro hu
  refine ⟨coord a r u, mem_ball.mpr ?_, chart_coord _ _ p⟩
  apply lt_of_mul_lt_mul_left _ p.le
  rw [← chart_dist a _ _ p, chart_coord _ _ p]
  exact mem_ball.mp hu

/-- A prescribed preimage at any point of a clear chart disk selects an
analytic branch on that disk. -/
public theorem chart_lift (p : 0 < r)
    (avoid : ∀ i < m, critical i c ∉ chart a r '' ball z δ)
    (hy : y ∈ ball z δ) (e : point c x m = chart a r y) :
    ∃ g : ℂ → ℂ, Inverse c m (chart a r) g (ball z δ) ∧ g y = x := by
  have maps : MapsTo (chart a r) (ball z δ) (ball (chart a r z) (r * δ)) := by
    rw [← chart_image_ball a z δ p]
    exact mapsTo_image _ _
  rw [chart_image_ball a z δ p] at avoid
  obtain ⟨f,hf,base,eq⟩ := ball_lift avoid (maps hy) e
  refine ⟨f ∘ chart a r, ⟨isOpen_ball, (chart_injective a p).injOn, ?_, ?_⟩, base⟩
  · exact fun u hu ↦ (hf _ (maps hu)).comp (chart_analytic a r u)
  exact fun u hu ↦ eq _ (maps hu)

/-- The inverse derivative norm in input coordinates. -/
@[expose] public def speed (c : ℂ) (m : ℕ) (r : ℝ) (x : ℂ) := r / ‖mulAt c x m‖

public lemma speed_pos (p : 0 < r) (avoid : ∀ i < m, critical i c ≠ point c x m) :
    0 < speed c m r x := by
  have h := lift_regular avoid
  rw [(state c x m).2.deriv] at h
  exact div_pos p (norm_pos_iff.mpr h)

public lemma Inverse.deriv_speed (u : Inverse c m (chart a r) g V)
    (p : 0 < r) (hw : w ∈ V) :
    ‖deriv g w‖ = speed c m r (g w) := by
  have d := u.node_deriv (j := m) le_rfl hw
  rw [node_last, (chart_deriv _ _ _).deriv] at d
  rw [d, norm_div, Complex.norm_real, Real.norm_of_nonneg p.le, speed]

local notation "I" => Icc (0 : ℝ) 1

/-- Uniform two-sided speed and displacement bounds. The constant depends
only on the normalized path and its clearance from the critical values. -/
public theorem motion {γ : ℝ → ℂ} {δ : ℝ} (cont : ContinuousOn γ I) (pos : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a c : ℂ} {r : ℝ} {m : ℕ} {x : ℝ → ℂ}, 0 < r →
      (∀ t ∈ I, ∀ i < m, critical i c ∉ chart a r '' ball (γ t) δ) →
      ContinuousOn x I → (∀ t ∈ I, point c (x t) m = chart a r (γ t)) →
      ∀ t ∈ I, speed c m r (x 0) / C ≤ speed c m r (x t) ∧
        speed c m r (x t) ≤ C * speed c m r (x 0) ∧
        dist (x t) (x 0) ≤ C * speed c m r (x 0) := by
  obtain ⟨C,hC,bound⟩ := path_transport cont pos
  refine ⟨C,hC,?_⟩
  intro a c r m x p avoid hx eq
  have h0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  refine bound x (fun t ↦ speed c m r (x t)) (speed_pos p ?_) ?_
  · exact fun i hi he ↦ avoid 0 h0 i hi ⟨γ 0, mem_ball_self pos, (he.trans (eq 0 h0)).symm⟩
  intro t ht
  obtain ⟨g,hg,base⟩ := chart_lift p (avoid t ht) (mem_ball_self pos) (eq t ht)
  have inj := hg.injective (j := m) le_rfl
  rw [node_last] at inj
  refine ⟨g, hg.ana, inj, ?_⟩
  intro u hu stays
  have sub := uIcc_subset_Icc ht hu
  have maps : MapsTo γ (uIcc t u) (ball (γ t) δ) := fun _ hv ↦ stays _ hv
  have clear : ∀ i < m, critical i c ∉ (chart a r ∘ γ) '' uIcc t u := by
    rintro i hi ⟨v,hv,he⟩
    exact avoid t ht i hi ⟨γ v, maps hv, he⟩
  have same : EqOn x (g ∘ γ) (uIcc t u) :=
    lift_unique isPreconnected_uIcc clear (hx.mono sub)
      (hg.ana.continuousOn.comp (cont.mono sub) maps)
      (fun _ h ↦ eq _ (sub h)) (fun _ h ↦ hg.endpt _ (maps h)) left_mem_uIcc base.symm
  have atU : x u = g (γ u) := same right_mem_uIcc
  exact ⟨atU, by rw [atU, hg.deriv_speed p (maps right_mem_uIcc)]⟩

end
end MandelbrotArea.Periods.Stationary
