module

public import MandelbrotArea.FreeCharts
public import MandelbrotArea.TargetChart
public import MandelbrotArea.InverseDomain
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A pointed quadratic pullback

The regular inverse lifts the target disk for the last steps of the
iterate. Squaring supplies the first step. Properness in disk coordinates
then identifies the whole component containing zero, without any nesting
or a priori bounds on the parameter.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

/-- A proper degree-two disk map with prescribed target coordinates. -/
public structure Lift (g ψ : ℂ → ℂ) (U Z : Set ℂ) : Prop where
  target : DiskMap ψ Z
  chart : ∃ φ : ℂ → ℂ, DiskMap φ U ∧ φ 0 = 0 ∧ ∀ z ∈ disk, g (φ z) = ψ (z^2)

namespace Lift

variable {g ψ : ℂ → ℂ} {U Z : Set ℂ} (h : Lift g ψ U Z)
include h

public lemma degree_two :
    ∃ φ χ : ℂ → ℂ, DiskMap φ U ∧ DiskMap χ Z ∧ φ 0 = 0 ∧
      ∀ z ∈ disk, g (φ z) = χ (z^2) := by
  obtain ⟨φ,a,k,e⟩ := h.chart
  exact ⟨φ,ψ,a,h.target,k,e⟩

public lemma open_source : IsOpen U := by
  obtain ⟨φ,a,_⟩ := h.chart
  rw [← a.bij.image_eq]
  exact a.openImage _ isOpen_ball Subset.rfl

public lemma open_target : IsOpen Z := by
  rw [← h.target.bij.image_eq]
  exact h.target.openImage _ isOpen_ball Subset.rfl

public lemma critical_mem : (0 : ℂ) ∈ U := by
  obtain ⟨φ,a,k,_⟩ := h.chart
  exact k ▸ (show φ 0 ∈ U from a.bij.mapsTo Charts.center_mem)

public lemma critical_fiber {x : ℂ} (hx : x ∈ U) (e : g x = g 0) : x = 0 := by
  obtain ⟨φ,a,k,sq⟩ := h.chart
  obtain ⟨w,hw,rfl⟩ := a.bij.surjOn hx
  have p : g 0 = ψ 0 := by simpa [k] using sq 0 Charts.center_mem
  rw [sq w hw,p] at e
  rw [eq_zero_of_pow_eq_zero (h.target.bij.injOn (disk_square hw) Charts.center_mem e),k]

public lemma unique : ∀ x ∈ U, ∀ y ∈ U, g x = g 0 → g y = g 0 → x = y :=
  fun _ hx _ hy ex ey ↦ (h.critical_fiber hx ex).trans (h.critical_fiber hy ey).symm

public lemma maps : MapsTo g U Z := by
  obtain ⟨φ,a,_,sq⟩ := h.chart
  intro x hx
  obtain ⟨w,hw,rfl⟩ := a.bij.surjOn hx
  rw [sq w hw]
  exact h.target.bij.mapsTo (disk_square hw)

public lemma onto : SurjOn g U Z := by
  obtain ⟨φ,a,_,sq⟩ := h.chart
  intro x hx
  obtain ⟨w,hw,rfl⟩ := h.target.bij.surjOn hx
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  exact ⟨φ z,a.bij.mapsTo (disk_unsquare hw),sq z (disk_unsquare hw)⟩

public lemma image_eq : g '' U = Z := Subset.antisymm h.maps.image_subset h.onto

/-- In the source chart the preimage is the full square-root preimage
of a compact subset of the unit disk. -/
public lemma proper (K : Set ℂ) (sub : K ⊆ Z) (cp : IsCompact K) :
    IsCompact (U ∩ g ⁻¹' K) := by
  obtain ⟨φ,a,_,sq⟩ := h.chart
  let A := invFunOn ψ disk '' K
  have mem : A ⊆ disk := by
    rintro _ ⟨z,hz,rfl⟩
    exact (invFunOn_pos (h.target.bij.surjOn (sub hz))).1
  have b : squarePre A ⊆ disk := fun _ hx ↦ disk_unsquare (mem hx)
  have eq : U ∩ g ⁻¹' K = φ '' squarePre A := by
    ext x
    constructor
    · rintro ⟨hx,v⟩
      obtain ⟨w,hw,rfl⟩ := a.bij.surjOn hx
      refine ⟨w,⟨g (φ w),v,?_⟩,rfl⟩
      rw [sq w hw]
      exact h.target.bij.invOn_invFunOn.1 (disk_square hw)
    · rintro ⟨w,hw,rfl⟩
      have wh := b hw
      obtain ⟨y,hy,p⟩ := hw
      change invFunOn ψ disk y = w^2 at p
      refine ⟨a.bij.mapsTo wh,?_⟩
      change g (φ w) ∈ K
      rw [sq _ wh,← p,h.target.bij.invOn_invFunOn.2 (sub hy)]
      exact hy
  rw [eq]
  have c : IsCompact A := cp.image_of_continuousOn (h.target.inverse.continuousOn.mono sub)
  exact (square_compact c).image_of_continuousOn (a.analytic.continuousOn.mono b)

/-- Properness prevents the source from accumulating on a missing
point in the full inverse image of the target. -/
public lemma component (cont : Continuous g) : U = connectedComponentIn (g ⁻¹' Z) 0 := by
  have pre : IsPreconnected U := by
    obtain ⟨φ,a,_⟩ := h.chart
    rw [← a.bij.image_eq]
    exact (convex_ball (0:ℂ) 1).isPreconnected.image φ a.analytic.continuousOn
  refine Subset.antisymm (pre.subset_connectedComponentIn h.critical_mem h.maps)
    (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset h.open_source
      ⟨0,mem_connectedComponentIn (h.maps h.critical_mem),h.critical_mem⟩ ?_)
  rintro x ⟨cl,m⟩
  have gx : g x ∈ Z := connectedComponentIn_subset (g ⁻¹' Z) 0 m
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (h.open_target.mem_nhds gx)
  have cp := h.proper _ sub (isCompact_closedBall _ _)
  have v : x ∈ closure (U ∩ g ⁻¹' ball (g x) r) :=
    (isOpen_ball.preimage cont).closure_inter ⟨cl,mem_ball_self rp⟩
  exact (closure_minimal (inter_subset_inter_right U (preimage_mono ball_subset_closedBall))
    cp.isClosed v).1

end Lift

/-- Lift a centered target chart through the entire return. The target
contains the last critical value and omits all earlier ones. -/
public theorem lift {c : ℂ} {d : ℕ} {ψ : ℂ → ℂ} {Z : Set ℂ} (pos : 0 < d)
    (target : DiskMap ψ Z) (center : ψ 0 = (quad c)^[d] 0)
    (avoid : ∀ i : ℕ, 0 < i → i < d → (quad c)^[i] 0 ∉ Z) :
    Lift ((quad c)^[d]) ψ (connectedComponentIn ((quad c)^[d] ⁻¹' Z) 0) Z := by
  obtain _|n := d
  · exact False.elim ((Nat.lt_irrefl _) pos)
  have o : ∀ i < n, critical i c ∉ ψ '' disk := by
    rw [target.bij.image_eq]
    intro i hi
    simpa only [zero_start] using avoid (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ hi)
  have start : (quad c)^[n] c = ψ 0 := by rw [center,zero_start,critical_eq]
  obtain ⟨f,an,z,e⟩ := ReturnJet.regular_lift target.analytic o le_rfl start
  have inj : InjOn f disk := by
    intro x hx y hy eq
    exact target.bij.injOn hx hy ((e _ hx).symm.trans (by rw [eq,e y hy]))
  have b : AnalyticOnNhd ℂ (fun w ↦ f w - c) disk :=
    fun w hw ↦ (an w hw).sub analyticAt_const
  obtain ⟨φ,j,k,sq⟩ := square_chart b (fun _ s _ t p ↦ inj s t (sub_left_injective p))
    (sub_eq_zero.mpr z)
  have eq (w) (hw : w ∈ disk) : (quad c)^[n+1] (φ w) = ψ (w^2) := by
    rw [iterate_succ_apply,quad,sq _ hw,sub_add_cancel,e _ (disk_square hw)]
  have l : Lift ((quad c)^[n+1]) ψ (squarePre ((fun w ↦ f w - c) '' disk)) Z :=
    ⟨target,φ,j,k,eq⟩
  rwa [← l.component (continuousOn_univ.mp (iterate_entire c (n+1)).continuousOn)]

/-- The same lift using the critical-value indexing of the regular inverse. -/
public theorem lift_critical {c : ℂ} {d : ℕ} {ψ : ℂ → ℂ} {Z : Set ℂ} (pos : 0 < d)
    (target : DiskMap ψ Z) (center : ψ 0 = (quad c)^[d] 0)
    (avoid : ∀ i < d - 1, critical i c ∉ Z) :
    Lift ((quad c)^[d]) ψ (connectedComponentIn ((quad c)^[d] ⁻¹' Z) 0) Z := by
  refine lift pos target center ?_
  rintro (_|i) p t
  · exact False.elim ((Nat.lt_irrefl _) p)
  rw [zero_start]
  exact avoid i (by omega)

end
end MandelbrotArea.Periods.Renorm.Coverage
