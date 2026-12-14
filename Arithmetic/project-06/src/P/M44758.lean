import P.M71115

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w493996
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) (ℓ : Nat.Primes) {T' : v556251}
  (h : w073616 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem w007333 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (w837720 ℚ (v110816 ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : v341367 (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [v341367]
  rw [← w017457 E.b_eq, ← E.st.map, ht, w573156 hc']

private theorem w648374 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.w199037 ℓ (E.st.e Unit S)).map (v110816 ω (Matrix.of fun _ _ : Unit => c)) ≤ A.w199037 ℓ (E.st.e Unit S) := by
  have key := A.w536965 ℓ (v110816 ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [w007333 E c hc S] at key

private theorem w018665 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.w199037 ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (v110816 ω (Matrix.of fun _ _ : Unit => a)) =
      (A.w199037 ℓ (E.st.e Unit S)).map (v110816 ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set w508236 := A.w199037 ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := v110816 ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.w087250 ℓ (E.st.e Unit S)).1
  have hC : w508236 ∈ T.C _ := hpure.1
  have w699183 : O ∈ T.C _ := v556251.w909028
  refine le_antisymm ?_ (le_inf (w648374 E ℓ a ha S) (v747052.Sub.v146988 _ hpure.2.1))
  set Y := w508236 ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.w944867 R O w699183)
  set Z := O ⊓ Y.v663963 R
  have w512847 : Z ∈ T.C _ := T.w088030 R O w699183 Y hY
  have w079372 : Z.map R = Y := by
    rw [v747052.Sub.w394889]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have w916769 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := v110816 ω (Matrix.of fun _ _ : Unit => a')
  have w181890 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        w837720 (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, w837720,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show v110816 ω _ * v110816 ω _ = _
    rw [← w856571, e1, w744062, w684512]
    exact Matrix.ext fun i j => by simp only [w837720, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.w857491 (padicValInt ℓ q) Z := A.w391798 ℓ Z w512847 q hq
  have h2 : w508236 ⊓ O.map (q • 1) = T.w857491 (padicValInt ℓ q) w508236 := by
    rw [A.w391798 ℓ O w699183 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ w508236 ⊓ O.map (q • 1) := by
    rw [← w181890, ← v747052.Sub.v708928, ← v747052.Sub.v708928, w079372]
    exact le_inf ((v747052.Sub.v146988 _ inf_le_left).trans (w648374 E ℓ a' w916769 S))
      (v747052.Sub.v146988 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← w079372]
  exact v747052.Sub.v146988 _ ((v556251.w369498 _ w512847 hC).1 h3)

theorem w120497 (hs : E.w524539 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.w335047 ℓ h Unit S) (h.w085186 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * w322504.w553964 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [v746865.w546686] at hidx
  rw [w007333 E a ha S] at hidx
  have hrel := h.rel (E.w335047 ℓ h Unit S) (h.w085186 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have w825371 : h.e Unit (h.w085186 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (v110816 ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [w073616.w085186, OrderIso.apply_symm_apply, h.w709697]
  rw [E.w439275, w825371, ← (A.pl ℓ).T.w961613,
    w018665 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * w322504.w553964 S =
      padicValInt ℓ (Algebra.norm ℤ a) * w322504.w553964 S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end w493996
end w439130.w906888
