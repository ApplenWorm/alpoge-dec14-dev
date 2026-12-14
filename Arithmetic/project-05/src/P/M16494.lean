import P.M42173
import P.M10455
import P.M79863
import P.M01556

open w403962.v050459
namespace w595962

open w313156 w277889

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

private theorem w665149 (g : ℕ) : w493923 g ≠ 0 := by
  unfold w493923
  positivity

theorem w117689 (g : ℕ) : 8 ∣ w493923 g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem w681018 (e : ℕ → ℕ) (g : ℕ) : w598664 e g ≠ 0 :=
  mul_ne_zero (w665149 g) (Nat.factorial_ne_zero _)

theorem w715496 (h : w299671 e C) {g M : ℕ} (hM : M ≠ 0) (hd : w598664 e g ∣ M) :
    w202749 g M (w996782 e C g M) :=
  w369916 h w602587 w692273 w111656
    (w375055 w602587 w692273 w111656)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (w117689 g)))
    ((w561484 g).w751606 w814561 w503005 (w665149 g)) hM hd
    ((w561484 g).w973394 w814561 w503005 w359012 w412323 w048753 (by
      positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (w117689 g)) ((dvd_mul_right _ _).trans hd))

theorem w079816 (h : w299671 e C) : w528229 (w598664 e) (w971160 e C) :=
  fun g =>
  ⟨w681018 e g, (w117689 g).mul_right _,
    w715496 h (w681018 e g) dvd_rfl⟩

private theorem w517450 :
    Computable w493923 ∧ Computable fun g => w748248 g (w493923 g) :=
  have h : Computable w493923 := by
    unfold w493923
    fun_prop
  ⟨h, w775731.comp .id h⟩

theorem w435228 (he : Computable e) : Computable (w555874 e) := by
  have h := (w974679.w931091 he).comp
    ((w497613 w775731).2.comp
      (Computable.id.pair w517450.1))
  unfold w555874
  simpa only [id] using h

theorem w388391 (he : Computable e) : Computable (w598664 e) := by
  have ⟨h₁, h₂⟩ := w517450
  have h₃ := (w497613 w775731).1.comp (Computable.id.pair h₁)
  have h := w470174.w912365 h₁ (w470174.w910520
    (w470174.w760388 (w470174.w760388 (w435228 he)
    (w470174.w912365 (w470174.w912365 h₃
      (w470174.w366488 h₁ (w470174.w912365 (.const 2) .id))) h₂))
      h₂))
  unfold w598664 v838020
  simpa only [id, w555874] using h

theorem w458866 (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (w971160 e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => w555874 e x.1 := (w435228 he).comp .fst
  have h₂ : Computable fun g =>
    w023460 (w211005 g (w598664 e g) (4 * (g + 1).factorial)) :=
    w993052.comp (w549644 .id (w388391 he) (by fun_prop))
  exact w470174.w760388 (w470174.w912365
    (w470174.w912365 h₁ (w470174.w760388 (h₂.comp .fst)
    (.const 1))) .snd)
    (w470174.w233243 (w470174.w223731
      (w470174.w580405 h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end w595962
