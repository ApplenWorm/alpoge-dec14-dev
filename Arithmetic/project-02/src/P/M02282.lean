import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w544988 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {K : IntermediateField Ω F}
    (a : Derivation ℤ F F) (e : F) (q : Polynomial K) :
    a (aeval e q) = aeval e (derivative q) * a e + q.sum (fun k c => e ^ k * a (c : F)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, derivative_add, map_add, hp, hq, Polynomial.sum_add_index]
    · ring
    · intro i; simp
    · intro i c c'; simp [mul_add]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow]
    have hn : ((n : K) : F) = (n : F) := map_natCast (algebraMap K F) n
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, IntermediateField.coe_mul, hn]
    ring

theorem w577838 : w604894 := by
  intro w282145 w633919 w626069 w932139 w741284 hSE w054985 L Ω F _ _ _ _ _ b hb w z a hw hfin hc hz
  have : FiniteDimensional Ω⟮z⟯ F := hfin
  have w775088 : ∀ r : Ω⟮z⟯, w (a r) ≤ w r := w054985 L Ω F b hb w z a hw hc hz
  have w592256 : Transcendental Ω z := ((w282145 L Ω F b hb) w z hw).2.1
  obtain ⟨n, v, w731994, w013595⟩ := w932139 L Ω F b hb z w592256 hfin
  obtain ⟨i0, w802658⟩ := (w013595 w).1 hw
  obtain ⟨r, e, w477261, w041700⟩ := w741284 L Ω F b hb z (Fin (n + 1)) v i0 hfin w013595
  have w271409 : ∀ c : Fin r → Ω⟮z⟯, w223440 v (∑ i, c i • e i) = Finset.univ.sup fun i => w (c i : F) := by
    intro c
    rw [w041700 c]
    simp only [Valuation.comap_apply, IntermediateField.algebraMap_apply, w802658]
  have he1 : ∀ k, w223440 v (e k) = 1 := by
    intro k
    have h := w271409 (Pi.single k 1)
    have hs : ∑ i, (Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i • e i = e k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · have := Finset.le_sup (f := fun i => w ((Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i : F))
        (Finset.mem_univ k)
      simpa using this
  have w500811 : ∀ f, w f ≤ w223440 v f := fun f => w802658 ▸ w123788 v f i0
  have hbound : ∀ C : ℝ≥0, 1 ≤ C → (∀ j, w (a (e j)) ≤ C) → ∀ f, w (a f) ≤ C * w223440 v f := by
    intro C w821773 w303194 f
    have hf : f ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [w477261]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).1 hf
    rw [w271409, map_sum]
    apply Valuation.map_sum_le
    intro k _
    have w960916 : w (c k : F) ≤ Finset.univ.sup fun i => w (c i : F) :=
      Finset.le_sup (f := fun i => w (c i : F)) (Finset.mem_univ k)
    have w789554 : w (e k) ≤ 1 := (w500811 (e k)).trans (he1 k).le
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [map_mul, mul_comm C]
      exact mul_le_mul' w960916 (w303194 k)
    · rw [map_mul]
      calc w (e k) * w (a (c k : F)) ≤ 1 * w (c k : F) := mul_le_mul' w789554 (w775088 (c k))
        _ ≤ C * Finset.univ.sup fun i => w (c i : F) := by
          rw [one_mul]; exact w960916.trans (le_mul_of_one_le_left (by positivity) w821773)
  have w264725 : ∀ j, w (a (e j)) ≤ 1 := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨w630743, hj1⟩ := hcon
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => w (a (e j))) ⟨w630743, Finset.mem_univ _⟩
    have w346052 : 1 < w (a (e j)) := lt_of_lt_of_le hj1 (hj w630743 (Finset.mem_univ _))
    have w532205 := hbound (w (a (e j))) w346052.le (fun k => hj k (Finset.mem_univ _))
    have w977828 : ∀ i, v i (e j) ≤ 1 := fun i => (w123788 v (e j) i).trans (he1 j).le
    obtain ⟨q, hq⟩ := hSE L Ω F b hb z (Fin (n + 1)) v hfin w013595 (e j) w977828
    obtain ⟨hqc, -, w146431⟩ := hq i0
    rw [w802658] at hqc w146431
    have hsum : w (q.sum fun k c => e j ^ k * a (c : F)) ≤ 1 := by
      rw [Polynomial.sum_def]
      apply Valuation.map_sum_le
      intro k _
      rw [map_mul, map_pow]
      have w582960 : w (e j) ≤ 1 := w802658 ▸ w977828 i0
      calc w (e j) ^ k * w (a (q.coeff k : F)) ≤ 1 * 1 :=
            mul_le_mul' (pow_le_one₀ (by positivity) w582960) ((w775088 _).trans (hqc k))
        _ = 1 := one_mul 1
    have w137697 : w (aeval (e j) (derivative q) * a (e j)) = w (a (e j)) := by
      rw [map_mul, w146431, one_mul]
    have heq : w (a (aeval (e j) q)) = w (a (e j)) := by
      rw [w544988, w.map_add_eq_of_lt_left (by rw [w137697]; exact lt_of_le_of_lt hsum w346052), w137697]
    have w789919 : w223440 v (aeval (e j) q) < 1 := (w922063 one_pos).2 fun i => (hq i).2.1
    have h := w532205 (aeval (e j) q)
    rw [heq] at h
    exact absurd h (not_le.2 (mul_lt_of_lt_one_right (lt_trans one_pos w346052) w789919))
  have hsup : ∀ f, w (a f) ≤ w223440 v f := fun f => by
    simpa using hbound 1 le_rfl w264725 f
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : 0 < w f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf)
  have w646646 : 0 < w223440 v f := lt_of_lt_of_le hwf (w500811 f)
  have hs0 : 0 < w f / w223440 v f := div_pos hwf w646646
  have hs1 : w f / w223440 v f ≤ 1 := div_le_one_of_le₀ (w500811 f) (by positivity)
  have w855606 : ∀ i, w024565 b (v i) := fun i =>
    (w633919 L Ω F b hb (v i) z ((w013595 (v i)).2 ⟨i, rfl⟩)).2.2 inferInstance
  obtain ⟨u, hu⟩ := w626069 L Ω F b hb (Fin (n + 1)) v w731994 w855606 (fun i => if i = i0 then 1 else 0)
    (w f / w223440 v f) hs0
  have hu0 : w (u - 1) < 1 := by
    have := hu i0
    simp only [w802658, ↓reduceIte] at this
    exact lt_of_lt_of_le this hs1
  have hwu : w u = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u) (by rw [map_one]; exact hu0)
    rwa [map_one] at this
  have w077111 : ∀ i, i ≠ i0 → v i u < w f / w223440 v f := by
    intro i hi
    have := hu i
    simpa [hi] using this
  have w905690 : w223440 v u ≤ 1 := w246239.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, w802658, hwu]
    · exact (w077111 i hi).le.trans hs1
  have w479733 : w223440 v (u * f) ≤ w f := w246239.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, w802658, map_mul, hwu, one_mul]
    · rw [map_mul]
      calc v i u * v i f ≤ (w f / w223440 v f) * w223440 v f := mul_le_mul' (w077111 i hi).le (w123788 v f i)
        _ = w f := div_mul_cancel₀ _ (ne_of_gt w646646)
  have w036682 : u * a f = a (u * f) - f * a u := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h1 : w (a (u * f)) ≤ w f := (hsup _).trans w479733
  have h2 : w (f * a u) ≤ w f := by
    rw [map_mul]; exact mul_le_of_le_one_right (by positivity) ((hsup u).trans w905690)
  calc w (a f) = w (u * a f) := by rw [map_mul, hwu, one_mul]
    _ = w (a (u * f) - f * a u) := by rw [w036682]
    _ ≤ max (w (a (u * f))) (w (f * a u)) := Valuation.map_sub _ _ _
    _ ≤ w f := max_le h1 h2

end w439130.w902588.w984841
