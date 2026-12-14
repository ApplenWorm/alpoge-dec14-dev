import P.M09064
import P.M51034

namespace w595962

open w242173.K w242173.K.w561525 Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : w529675 (Fin g) 2 → w529675 (Fin g) M} {γ : w618230 (Fin g)}

private theorem w451824 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    v422919 n (l + l') = v422919 n l + v422919 n l' := by
  rw [v422919, w240570, smul_add, v422919, v422919]

private theorem w569030 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : v422919 n (-l) = -v422919 n l := by
  ext <;> simp [v422919, w502884]

private theorem w638729 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : w529675 (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := v040221 (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : w529675 (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem v154270.symm (h : v154270 N a a') : v154270 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [w569030, ← hl, neg_sub]⟩

theorem v154270.v873494 (hM : M ≠ 0) (hN : N ∣ M) (h : v154270 N a a') : v154270 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, v422919, v422919, w586524, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem w642523 (a : V (Fin g)) (b : w529675 (Fin g) N) : v154270 N (a + v749107 b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, w971033, v422919]⟩

theorem w109969 : v154270 N a 0 ↔ ∃ l, a = v422919 N l := by
  simp only [v154270, sub_zero]

theorem v154270.w828406 (hN : N ≠ 0) (h : v154270 N a' a) : ∃ b : w529675 (Fin g) N, v154270 1 a' (a + v749107 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := w638729 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, w971033, v422919, v422919, w240570, w586524, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem w618230.w828406 (γ : w618230 (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : w529675 (Fin g) N) :
    ∃ b' : w529675 (Fin g) N, v154270 1 (γ.map (a + v749107 b')) (γ.map a + v749107 b) := by
  have h : v154270 N (γ.map (γ.map.symm (γ.map a + v749107 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact w642523 _ _
  obtain ⟨b', hb⟩ := ((γ.w819990 _ _ _).1 h).w828406 hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.w819990 _ _ _).2 hb.symm⟩

theorem w618230.w936063 (γ : w618230 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : v154270 M a 0) :
    ∃ b : w529675 (Fin g) M, v154270 1 (γ.map (v749107 b)) a := by
  have h' : v154270 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.v873494 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.w819990 _ _ _).1 h').w828406 hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.w819990 _ _ _).2 hb.symm⟩

theorem v154270.w083027 (hP : w824741) (h : v154270 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, v154270 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, w421579 Ω → ∀ j, w324956 Ω a' j = η * w324956 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [v422919, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω w976298 j => hm ▸ (hP g Ω w976298 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := w109969.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have w918091 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), v422919, w370283, w319795]
    congr 1
    push_cast
    field_simp

theorem w325140 (hP : w824741) (w976298 : w421579 Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, v154270 1 (A i) (A' i)) : ‖v615937 Ω A‖ = ‖v615937 Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).w083027 hP
  have h3 : v615937 Ω A = (∏ i, η i) * v615937 Ω A' := by
    simp only [v615937, h2 _ Ω w976298]
    exact det_mul_column η _
  simp [h3, h1]

theorem w304798 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * w324956 Ω (A i) j).det = (∏ i, η i) * v615937 Ω A := by
  exact det_mul_column η _

theorem w845024 (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem w769579.w804374 (hP : w824741) (hA : w038650) (h : w769579 N R F) (hN : N ≠ 0)
    (w976298 : w421579 Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → w529675 (Fin g) N, (v615937 Ω fun i => a + v749107 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω w976298
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' w976298 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.w828406 a hN (I i)
  rw [← w325140 hP (h.w499241 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + v749107 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.w814037 _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem w769579.w751606 (hP : w824741) (hA : w038650) (h : w769579 N R F) (hN : N ≠ 0) :
    v924004 g N := by
  intro Ω w976298 a h0
  obtain ⟨I, hI⟩ := h.w804374 hP hA hN w976298 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => w714227 _) hI
    ((w304798 Ω (fun i => ex (sym (v749107 (I i)) a)) fun i => a + v749107 (I i)).symm.trans (congrFun h0 I))

theorem w501563 (hP : w824741) (hC : w775907) (hM : M ≠ 0) (h₄ : 4 ∣ M) (w976298 : w421579 Ω) :
    ∃ χ : w529675 (Fin g) 2 → w529675 (Fin g) M, w134742 χ ∧ ∀ c, w385834 Ω (v749107 (χ c)) ≠ 0 := by
  have key (c : w529675 (Fin g) 2) : ∃ b : w529675 (Fin g) M, v154270 2 (v749107 b) (v422919 4 (up c)) ∧ w385834 Ω (v749107 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω w976298 (v422919 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.v873494 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((w109969.2 ⟨_, rfl⟩).v873494 hM h₄)).w828406 hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.w083027 hP
    refine ⟨b, (hb.symm.v873494 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω w976298 a).1, hη Ω w976298, (hP g Ω w976298 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := w109969.1 hq
  obtain ⟨c, l', rfl⟩ := w638729 two_ne_zero l
  refine ⟨c, (h1 c).trans (v154270.symm ⟨l', ?_⟩)⟩
  rw [w451824, add_sub_cancel_left, v422919, v422919, w586524, smul_smul]
  norm_num

end w595962
