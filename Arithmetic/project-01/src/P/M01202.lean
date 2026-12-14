import P.M06462

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module

noncomputable section
namespace w357067.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : w811617 n → k}
open w123946.w136695

theorem w305243 (h : w702885 2 E θ) (a : w811617 n) {l} (hl : l ∈ w829584 n) :
    w972854 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + w419095 a l)) • w972854 4 E θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * w041028 _ (w837989 b) l = z := by
    obtain ⟨w, rfl⟩ := w230604.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, w819346 four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← w584172, w419095, w662402, dotProduct]⟩
  rw [Pi.smul_apply, w972854, w972854, smul_add, add_right_comm, h.w443008 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)), ← w289849 h z, ← h.add,
    ← hz]
  congr 2
  simp only [w584172, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem den (a : w811617 n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ w829584 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), w938414.v509008.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end w357067.K

namespace w357067.w664428

variable {e : w340002 →+* ℂ} {ε : ℚ → w340002}

theorem w098012 {n : Type} [Fintype n] [DecidableEq n] {L : w870640} [NumberField L] (Y : Ab L e ε n) {τ : v419327 L}
    (f : w073952 Y.Φ τ (2 * 4 ^ 2)) {a a' : w811617 n} (u : Y.Φ τ a = a') :
    ∃ c : w340002, ∀ b, τ.1 (w123946.w972854 4 ε Y.θ a b) = c * w123946.w972854 4 ε Y.θ a' b := by
  have h := Y.w691979.w178655 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, w188269, u₃⟩ := w863283 Y.w691979 τ (N := 2 * 4 ^ 2 * m) (by positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ w829584 n := w234642 (dvd_mul_left _ _) hm
  have w := K.w305243 h a' (QuotientAddGroup.eq_iff_sub_mem.1 ((w188269 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := w136695.w454351 four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := w286834 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • w837989 b ∈ w829584 n := w234642 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ w829584 n := smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [w123946.w972854, w123946.w972854, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.w443008 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (ε (w419095 (w837989 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [w136695.w584172, map_add, LinearMap.add_apply]
  linear_combination w136695.w403633 y (4 • U a)

end w357067.w664428
