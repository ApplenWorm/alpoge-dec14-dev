import P.M90018
import P.M10328
import P.M47652
import P.M19542
import P.M63649

set_option autoImplicit false
noncomputable section
namespace w872523.P.w559070
open Matrix w581521.w418758
variable {a b c : Type}
theorem w377413 {N : ℕ+} {A B : Matrix a b ℤ} (k : v930430 (ZMod N) A = v930430 (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def v780494 (N : ℕ+) : w603599 →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp w603599.subtype
theorem w305434 [Fintype b] (N : ℕ+) (A : Matrix a b w603599) (B : Matrix b c w603599) : w293067 N (A * B) = w293067 N A * w293067 N B := Matrix.map_mul (f := v780494 N)
theorem w393610 (N : ℕ+) (A : Matrix a b ℤ) : w293067 N (v930430 w603599 A) = v930430 (ZMod N) A := by ext i j; exact map_intCast (v780494 N) _
theorem w620623 (N : ℕ+) (A : Matrix a b w603599) : ∃ r, v930430 (ZMod N) r = w293067 N A := ⟨(w293067 N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem w595417 (A : Matrix a b ℤ) : v708981 (w622489 A) = v930430 ℝ A := by ext i j; exact Rat.cast_intCast _
end w872523.P.w559070

open Matrix w581521.w418758 w872523.P.w559070 in
theorem w872523.P.w362200 (_ : w872523.w023956) (a1 : w810138.w496287) : w872523.w355281 := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, w513829, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, w925231, f⟩, N₀, o, g⟩ := v537254 rfl hE w513829
  obtain ⟨s1, s2⟩ := w810138.w994896.w982188 w810138.w465531 sp hτ
  simp only [w595417] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, w925231, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : w409063 k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine w581521.w418758.v939934 w810138.w550940 w810138.w465531 a1 mk sp o fun N w314287 w269440 => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, w314287⟩, rfl⟩
  obtain ⟨r, hr⟩ := w620623 N (L.ρ s)
  obtain ⟨r', hr'⟩ := w620623 N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N w314287
  refine g N w269440 (u' N) r r' c (fun i => w377413 ?_) hc (w377413 ?_)
  · rw [w099627, w099627, hr, ← hu, ← w393610, ← w305434, ← w305434, hφ]
  · rw [w099627, hr, hr', ← w305434, ← map_mul, mul_inv_cancel, map_one, ← w393610]
    exact congrArg (w293067 N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
