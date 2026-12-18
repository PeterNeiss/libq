module

public import Libq.Poly
public import Libq.Trig

/-!
# The fit of atan

`atan_fit` (math/detail/minimax.hpp) against arctan's series on the fit's interval, checked in the kernel, and the
constants of `atan_k` (fp.hpp) in exact rationals.
-/

@[expose] public section

namespace Libq

/-- The bound of the reduced argument (`t_max`), its square, and the least atan(t)/t there. -/
def tMax : ℚ := 2681 / 10000
def zAtan : ℚ := tMax ^ 2
def atanMin : ℚ := 1 - zAtan / 3

/-! ## The fit -/

/-- The first `M` terms of atan(t)/t in t². -/
def atanTaylor (M : ℕ) : List ℚ := (List.range M).map fun k => (-1) ^ k / ((2 * k + 1 : ℕ) : ℚ)

def atanCertificate (N : ℕ) : Bool :=
  let t := atanTaylor (2 * N + 4)
  let e := scaleP (57 / 50 * dyadic (atanFit N).err) t
  let d := addP (atanFit N).poly (scaleP (-1) t)
  nonnegOn (addP e d) 8 0 zAtan && nonnegOn (addP e (scaleP (-1) d)) 8 0 zAtan

set_option maxHeartbeats 4000000 in
theorem atanCertificate_holds {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) : atanCertificate N = true := by
  interval_cases N <;> decide +kernel

theorem atanFit_facts {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) :
    zAtan ^ (2 * N + 4) ≤ 4 / 1000 * dyadic (atanFit N).err ∧ 0 < dyadic (atanFit N).err
      ∧ dyadic (atanFit N).err ≤ 1 / 1000 ∧ (atanFit N).doubles = true ∧ (atanFit N).poly.length = N := by
  interval_cases N <;> decide +kernel

/-- `atan_k`'s constants: Horner's error at the rounded square, `PolyAbs`, `Rel` and `Abs`, before `up`. -/
def atanHornerErr (N : ℕ) : ℚ := (hornerBound (atanFit N).at (fun _ => 0) zAtan (10001 / 10000 * u) N 0).2
def atanPolyAbs (N : ℕ) : ℚ := atanHornerErr N + dyadic (atanFit N).err
def atanRel (N : ℕ) : ℚ := atanPolyAbs N / atanMin + u
def atanAbs (N : ℕ) : ℚ := tMax * atanPolyAbs N + 3 * tMax * u + 121 / 100 * (u / 4) * (3 / 4) + u / 2 + rTrig * u
  + u / 2 + 111 / 100 * (u / 2) + 15708 / 10000 * u

theorem atanRel_facts {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 11) :
    0 ≤ atanHornerErr N ∧ atanHornerErr N ≤ 1 / 10000 ∧ atanRel N ≤ 1 / 5000 := by
  interval_cases N <;> decide +kernel

end Libq
