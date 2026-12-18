module

public import MandelbrotArea.UnitQuadrature
public import MandelbrotArea.TentIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuous elementary density for a summable sequence of lattice masses
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section


@[expose] public def density (F : ℝ → ℝ) (t : ℝ) :=
  (|F (plateau 4 t)| / Real.exp ((plateau 4 t + 1)*Real.log 4)) * weight t

@[expose] public def Represents (S : ℝ) (g : ℝ → ℝ) :=
  Elementary g ∧ (∀ t, 0 ≤ g t) ∧ Tendsto g atTop (𝓝 0) ∧
    IntegrableOn g (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), g x) = S

variable {F : ℝ → ℝ} {d : ℕ → ℕ} {S x : ℝ}

public theorem Elementary.density_of (a : Elementary F) : Elementary (density F) := by
  have p := four.level input
  exact ((a.comp p).abs.div (((p.add one).mul (four.log (by intro; norm_num))).exp)
    (fun _ ↦ Real.exp_pos _)).mul weight_elementary

public lemma density_nonneg (F : ℝ → ℝ) (x : ℝ) : 0 ≤ density F x :=
  mul_nonneg (by positivity) (weight_nonneg x)

public lemma scale (v : ∀ n : ℕ, F n = (d n : ℝ)) (n : ℕ)
    (l : (n:ℝ) ≤ x) (r : x ≤ n+1) :
    density F x = jump d n * weight x := by
  have h := weighted (fun t ↦ |F t| / Real.exp ((t+1)*Real.log 4)) n
    (sub_nonneg.mpr l) (show x-n ≤ 1 by linarith)
  rw [add_sub_cancel] at h
  rw [v n,show |(d n:ℝ)| = (d n:ℝ) from abs_of_nonneg (by positivity),← Nat.cast_succ n,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 4)] at h
  exact h

public lemma cell_mass (v : ∀ n : ℕ, F n = (d n : ℝ)) (n : ℕ) :
    (∫ x in Ioc (n:ℝ) (n+1), density F x) = jump d n := by
  have e : EqOn (density F) (fun x ↦ jump d n * weight x) (Ioc n (n+1)) :=
    fun _ h ↦ scale v n h.1.le h.2
  rw [setIntegral_congr_fun measurableSet_Ioc e,MeasureTheory.integral_const_mul,
    weight_period,mul_one]

public lemma density_tendsto (v : ∀ n : ℕ, F n = (d n : ℝ)) (h : HasSum (jump d) S) :
    Tendsto (density F) atTop (𝓝 0) := by
  have u := (h.summable.tendsto_atTop_zero.comp
    (tendsto_nat_floor_atTop (α:=ℝ))).const_mul 4
  rw [mul_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall (density_nonneg _))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x l
  rw [scale v _ (Nat.floor_le l) (Nat.lt_floor_add_one x).le,mul_comm,comp_apply]
  apply mul_le_mul_of_nonneg_right _ (by unfold jump; positivity)
  unfold weight
  have b : max 0 (1-4*|triangle (x-1/2)|) ≤ 1 := max_le zero_le_one
    (sub_le_self _ (by positivity))
  linarith

private lemma strips_all :
    (⋃ n : ℕ, Ioc (n:ℝ) (n+1)) = Ioi (0:ℝ) := by
  ext x
  rw [mem_iUnion,mem_Ioi]
  refine ⟨fun ⟨n,l,_⟩ ↦ (Nat.cast_nonneg n).trans_lt l,fun p ↦ ?_⟩
  obtain ⟨n,h⟩ := exists_nat_ge x
  induction n with
  | zero => simp at h; exact (p.not_ge h).elim
  | succ n ih =>
    rcases le_or_gt x (n:ℝ) with t|t
    · exact ih t
    exact ⟨n,t,by simpa using h⟩

private lemma strips_disjoint :
    Pairwise (fun i j : ℕ ↦ Disjoint (Ioc (i:ℝ) (i+1)) (Ioc (j:ℝ) (j+1))) := by
  intro i j v
  apply disjoint_left.mpr
  intro x a b
  rcases v.lt_or_gt with e|e
  · exact b.1.not_ge (a.2.trans (by exact_mod_cast e))
  exact a.1.not_ge (b.2.trans (by exact_mod_cast e))

public theorem represents (a : Elementary F) (v : ∀ n : ℕ, F n = (d n : ℝ))
    (h : HasSum (jump d) S) : Represents S (density F) := by
  have j : IntegrableOn (density F) (⋃ n : ℕ, Ioc (n:ℝ) (n+1)) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · intro n
      exact a.density_of.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · simp only [Real.norm_of_nonneg (density_nonneg F _),cell_mass v]
      exact h.summable
  have w := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) strips_disjoint j
  simp only [strips_all,cell_mass v] at w
  rw [strips_all] at j
  exact ⟨a.density_of,density_nonneg _,density_tendsto v h,j,w.unique h⟩

end
end MandelbrotArea.ArithmeticTerm
