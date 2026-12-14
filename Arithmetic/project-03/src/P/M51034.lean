import P.M75553
import P.M44587

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem v154270.v419109 (n : ℕ) (a : V ν) : v154270 n a a :=
  ⟨0, by rw [v422919, w561525.w488219, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem v154270.trans {n : ℕ} {a b c : V ν} (h : v154270 n a b) (h' : v154270 n b c) :
    v154270 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', v422919, v422919, v422919, w561525.w240570, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem v154270.w955924 {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : v154270 2 a b) :
    v154270 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have w450000 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, v422919, v422919, w561525.w586524, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem w618230.w914778 (γ : w618230 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (v422919 M l) = v422919 M l' := by
  obtain ⟨l', hl⟩ := ((γ.w819990 M (v422919 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.w955924 hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem w618230.w280352 : ∃ γ : w618230 ν, ∀ Ω, γ.w891620 Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, v154270.v419109 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem w618230.w904714 (γ δ : w618230 ν) :
    ∃ ε : w618230 ν, ∀ Ω W Z, γ.w891620 Ω W → δ.w891620 W Z → ε.w891620 Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.w819990 n _ _).trans (γ.w819990 n a a'),
    ((δ.w819990 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.w814037, δ.w814037, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.w914778 hM h0 l
      rw [mul_pow, hl, γ.w033751 M l hM, δ.w033751 M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end w595962
