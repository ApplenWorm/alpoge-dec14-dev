import P.M86950
import P.M00818
set_option autoImplicit false

namespace w858682.w944558
attribute [local irreducible] w456828.w731930
open w456828
theorem w734456 (g : ℕ) : w236842 g ≤ T 20 g :=
  have a : ∀ {j}, Le j (T 0 g) g := Le.v570375 (w433651 0 g)
  w560616 9 0 (Le.mul (Le.mul Le.v952775 (Le.mul (Le.mul a a) (Le.add a Le.v952775))) (Le.add (Le.pow (Le.add a Le.v952775) a) Le.v952775))
theorem w972899 : w627503 := fun _ _ _ _ _ _ _ _ _ _ g _ _ f s a m ⟨_, p0, p1, p2⟩ => by
  obtain ⟨Q, q0, -, -, w358612, w862949⟩ := lead p0 p1 p2
  obtain ⟨q, r1, r2, w080042⟩ := v537254 f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 s (Polynomial.leadingCoeff_ne_zero.2 q0) (w358612.trans (Nat.le_mul_self g))
  obtain ⟨p, t1, t2⟩ := w080042 a m (mul_comm a _ ▸ (w862949.up (Nat.le_mul_self g)).w113447)
  exact ⟨p, q, t1.trans (w734456 g), r1.trans (w734456 g), r2, t2⟩
theorem v675756 : w672629 := fun _ _ _ _ _ _ _ _ _ _ cr _ _ g l _ _ f f' u => by
  obtain ⟨Δ, d0, d1, d2⟩ := den ((Fintype.card_fin l).ge.trans (Nat.le_of_add_left_le f'.2.1)) f'.2.2
  obtain ⟨q, r1, r2, w080042⟩ := v537254 f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 u d0 d1
  exact ⟨q, w161764 (r1.trans (w734456 g)), r2, fun γ m e e0 h => (w080042 γ m (w777373 f.1 cr.dual ((map_ne_zero_iff _ f.1).2 d0) (w779882.w455305 d1) d2 e0 h)).imp
    fun _ p => ⟨w161764 (p.1.trans (w734456 g)), p.2⟩⟩
end w858682.w944558
