module

public import MandelbrotArea.ThetaChannels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Three values of the same quintic lattice series

The positive argument detects the exceptional area. The negative
one gives F(1). At the imaginary argument the real part measures
the full Mandelbrot set, and the imaginary part is the unweighted
sum of the scaled radial limits.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open MeasureTheory Periods
open Complex (I)

public lemma components_sum : volume.real attracting = volume.real M - volume.real exceptional := by
  rw [attracting,← Grid.sum_area,period_sum.tsum_eq]

public lemma transform {w : ℂ} (h : w^4 = 1) :
    HasSum (term P (w/4))
      ((16 - 2*(volume.real M:ℂ) + 4*(volume.real attracting:ℂ) + (F 1:ℂ))/4 +
        (16 - 4*(volume.real M:ℂ) - (F 1:ℂ))*(w/4) +
        (16 - 6*(volume.real M:ℂ) + 4*(volume.real attracting:ℂ) + (F 1:ℂ))*(w^2/4) +
        (16 - 4*(volume.real M:ℂ) - (F 1:ℂ) + 8*(volume.real attracting:ℂ))*(w^3/4)) := by
  convert channels h using 1
  norm_num [Fin.sum_univ_succ,values,evenTarget]
  ring

public theorem at_quarter :
    HasSum (term P (1/4)) (16 - 4*(volume.real exceptional:ℂ)) := by
  have a := transform (one_pow 4 : (1:ℂ)^4 = 1)
  convert a using 1
  rw [components_sum,Complex.ofReal_sub]
  ring

public theorem at_negative : HasSum (term P (-1/4)) (F 1:ℂ) := by
  have a := transform (w:=-1) (by norm_num)
  convert a using 1
  ring

public theorem at_imaginary :
    HasSum (term P (I/4)) ((volume.real M:ℂ) - 2*(volume.real attracting:ℂ)*I) := by
  have a := transform (w:=I) (by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num)
  convert a using 1
  rw [show I^3 = I^2*I from pow_succ _ _,Complex.I_sq]
  ring

public theorem area : volume.real M = (theta P (I/4)).re := by
  rw [theta,at_imaginary.tsum_eq]
  simp

public theorem attract : volume.real attracting = -(theta P (I/4)).im/2 := by
  rw [theta,at_imaginary.tsum_eq]
  simp

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = ((theta P (I/4)).im:ℂ) := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [h,attract]
  push_cast
  ring

public theorem direct_F : F 1 = (theta P (-1/4)).re := by
  rw [theta,at_negative.tsum_eq,Complex.ofReal_re]

public theorem gap : volume.real exceptional = (16 - (theta P (1/4)).re)/4 := by
  rw [theta,at_quarter.tsum_eq]
  norm_num

public theorem null_iff : volume exceptional = 0 ↔ theta P (1/4) = 16 := by
  have h := measure_ne_top_of_subset (show exceptional ⊆ M from Set.sdiff_subset) Interior.finite_M
  rw [← measureReal_eq_zero_iff h,theta,at_quarter.tsum_eq]
  simp

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (-(theta P (I/4)).im/2)) := by
  rw [← attract,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem interior :
    (∑' q, volume.real (layer q)) = -(theta P (I/4)).im/2 := by
  rw [← attract,attracting,← Grid.sum_area]

public theorem grid :
    Tendsto gridGap atTop (𝓝 ((16 - (theta P (1/4)).re)/4)) :=
  gap ▸ gap_converges

end
end MandelbrotArea.LatticeTheta
