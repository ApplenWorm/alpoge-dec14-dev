module
public import P.M35595

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨hA₁, hA₂⟩, w259668, w539986, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA₁.trans hg, fun i => (hA₂ i).trans hg⟩, w259668.trans hg,
    fun i j => (w539986 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem w180788 : ht (0 : F) = 0 := by
  unfold ht
  simp

private theorem w005461 : ht (1 : F) = 0 := by
  unfold ht
  simp

private theorem w862560 {H : ℝ} (hH : 0 ≤ H) (j : ℕ) : ht ((1 : F[X]).coeff j) ≤ H := by
  rw [coeff_one]
  split_ifs <;> simp [w180788, w005461, hH]

private theorem w647756 (t y : K) (g : ℕ) {H : ℝ} (hH : 0 ≤ H) : v208099 F t y g H 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp,
    fun i j => by simp [w180788, hH], w862560 hH, by simp⟩

private theorem w529034 (t y : K) (r : F[X]) {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hr : r.natDegree ≤ g) (hrc : ∀ j, ht (r.coeff j) ≤ H) : v208099 F t y g H (aeval t r) := by
  refine ⟨C r, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    w862560 hH, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hr]
  · rw [coeff_C]
    split_ifs
    · exact hrc j
    · simp [w180788, hH]

private theorem w053269 (t y : K) (Δ : F[X]) (hΔ : Δ ≠ 0) (i j : ℕ) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hi : i ≤ g) (hj : j ≤ g) (w760243 : Δ.natDegree ≤ g)
    (w072802 : ∀ k, ht (Δ.coeff k) ≤ H) : v208099 F t y g H (t ^ i * y ^ j / aeval t Δ) := by
  by_cases h0 : aeval t Δ = 0
  · rw [h0, div_zero]
    exact ⟨0, Δ, hΔ, ⟨by simp, fun k => by simp⟩, w760243, fun k l => by simp [w180788, hH], w072802,
      by simp⟩
  · refine ⟨monomial j (monomial i 1), Δ, hΔ, ⟨(natDegree_monomial_le _).trans hj, fun k => ?_⟩,
      w760243, fun k l => ?_, w072802, ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact (natDegree_monomial_le _).trans hi
      · simp
    · rw [coeff_monomial]
      split_ifs
      · rw [coeff_monomial]
        split_ifs <;> simp [w180788, w005461, hH]
      · simp [w180788, hH]
    · rw [eval₂_monomial]
      field_simp
      simp [mul_comm]

private theorem w206269 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 1 ≤ G b :=
  ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem w124973 {G : ℕ → ℕ} (hG : w767388 G) (c : ℕ) : G c * (1 + c) ≤ G (G c) := by
  have h1 := w206269 hG c
  have h2 := hG.2 (G c)
  have h3 : (G c + 2) ^ 2 ≤ (G c + 2) ^ (G c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) {s s' : ℕ} (h : s ≤ s') :
    G^[s] g ≤ G^[s'] g :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (w206269 hG b)) h g

private theorem w169035 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ G^[s] g := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_left 1 _).trans (w206269 hG _)

variable {G : ℕ → ℕ} {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}

private theorem w030856 (hG : w767388 G) (hH : 0 ≤ H) {s s' : ℕ} (h : s ≤ s') {f : K}
    (hf : v208099 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    v208099 F t y (G^[s'] g) (G^[s'] g * (1 + H)) f := by
  have hle := w496146 hG g h
  exact w645148 hf hle (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith))

private theorem w491490 (hG : w767388 G) (hL : w592678 G) (hP : w887255 P t y) (hD : D t = 1)
    (w795580 : w027929 P g) (hH : v319926 P ≤ H) (w152520 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) {a b : K}
    (ha : v208099 F t y (G^[s] g) (G^[s] g * (1 + H)) a)
    (hb : v208099 F t y (G^[s] g) (G^[s] g * (1 + H)) b) (f : K)
    (hf : f = a + b ∨ f = a * b ∨ f = D a) :
    v208099 F t y (G^[s + 2] g) (G^[s + 2] g * (1 + H)) f := by
  have e2 : G^[s + 2] g = G (G (G^[s] g)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e2]
  have w783857 : g ≤ G^[s] g := w496146 hG g (Nat.zero_le s)
  have hc1 : (1 : ℝ) ≤ G^[s] g := by exact_mod_cast w169035 hG g hs
  have w237745 : w027929 P (G^[s] g) := ⟨w795580.1.trans w783857, fun i => (w795580.2 i).trans w783857⟩
  have w837062 : v319926 P ≤ G^[s] g * (1 + H) := by nlinarith
  have key := ((hL F K P t y D (G^[s] g) (G^[s] g * (1 + H)) hP hD w237745 w837062).2 a b ha hb).1 f
    (by rcases hf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  refine w645148 key ((Nat.le_succ _).trans (w206269 hG _)) ?_
  have hm : ((G (G^[s] g) : ℕ) : ℝ) * (1 + (G^[s] g : ℝ)) ≤ (G (G (G^[s] g)) : ℝ) := by
    exact_mod_cast w124973 hG (G^[s] g)
  have w568790 : (0 : ℝ) ≤ G (G^[s] g) := Nat.cast_nonneg _
  calc (G (G^[s] g) : ℝ) * (1 + G^[s] g * (1 + H))
      ≤ (G (G^[s] g) : ℝ) * ((1 + G^[s] g) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) w568790
    _ = ((G (G^[s] g) : ℝ) * (1 + G^[s] g)) * (1 + H) := by ring
    _ ≤ (G (G (G^[s] g)) : ℝ) * (1 + H) := mul_le_mul_of_nonneg_right hm (by linarith)

private theorem w256059 (hG : w767388 G) (hL : w592678 G) (hP : w887255 P t y)
    (hD : D t = 1) (w795580 : w027929 P g) (hH : v319926 P ≤ H) (w152520 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s)
    {x : K} (hx : v208099 F t y (G^[s] g) (G^[s] g * (1 + H)) x) (k : ℕ) :
    v208099 F t y (G^[s + 2 * k] g) (G^[s + 2 * k] g * (1 + H)) ((k : K) * x) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact w647756 t y _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  | succ k ih =>
    have hx' := w030856 hG w152520 (show s ≤ s + 2 * k by omega) hx
    have h := w491490 (D := D) hG hL hP hD w795580 hH w152520 (s := s + 2 * k) (by omega) ih hx' _
      (Or.inl rfl)
    rw [show s + 2 * (k + 1) = s + 2 * k + 2 by ring]
    convert h using 1
    push_cast
    ring

private theorem w928567 (hG : w767388 G) (hL : w592678 G) (hP : w887255 P t y)
    (hD : D t = 1) (w795580 : w027929 P g) (hH : v319926 P ≤ H) (w152520 : 0 ≤ H) {r : F[X]}
    (hr : v208099 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : v208099 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {e i : ℕ}
    (he : e ≤ g) (hi : i ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : v208099 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    v208099 F t y (G^[s + (2 * g + 6)] g) (G^[s + (2 * g + 6)] g * (1 + H))
      (w296466 D t r e i f) := by
  have hrs := w030856 hG w152520 (show 4 ≤ s + 2 by omega) hr
  have w079957 := w030856 hG w152520 (show 4 ≤ s by omega) hr'
  have h1 := w491490 hG hL hP hD w795580 hH w152520 (by omega) hf hf (D f) (Or.inr (Or.inr rfl))
  have h2 := w491490 hG hL hP hD w795580 hH w152520 (s := s + 2) (by omega) hrs h1 _
    (Or.inr (Or.inl rfl))
  have h3 := w256059 hG hL hP hD w795580 hH w152520 (s := s + 2 + 2) (by omega) h2 e
  have h4 := w491490 hG hL hP hD w795580 hH w152520 (by omega) w079957 hf _ (Or.inr (Or.inl rfl))
  have h5 := w256059 hG hL hP hD w795580 hH w152520 (s := s + 2) (by omega) h4 i
  have w977972 := w030856 hG w152520 (show s + 2 + 2 + 2 * e ≤ s + 2 * g + 4 by omega) h3
  have w095809 := w030856 hG w152520 (show s + 2 + 2 * i ≤ s + 2 * g + 4 by omega) h5
  have w911673 := w491490 hG hL hP hD w795580 hH w152520 (by omega) w977972 w095809 _ (Or.inl rfl)
  rw [show s + (2 * g + 6) = s + 2 * g + 4 + 2 by ring]
  exact w911673

private theorem w958730 (hG : w767388 G) (hL : w592678 G) (hP : w887255 P t y)
    (hD : D t = 1) (w795580 : w027929 P g) (hH : v319926 P ≤ H) (w152520 : 0 ≤ H) {r : F[X]}
    (hr : v208099 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : v208099 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {i : ℕ}
    (hi : i ≤ g) (n : ℕ) (hn : n ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : v208099 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    v208099 F t y (G^[s + n * (2 * g + 6)] g) (G^[s + n * (2 * g + 6)] g * (1 + H))
      (w747323 D t r i n f) := by
  induction n with
  | zero => simpa [w747323] using hf
  | succ n ih =>
    have h := w928567 hG hL hP hD w795580 hH w152520 hr hr' (e := n + 1) hn hi
      (show 4 ≤ s + n * (2 * g + 6) by omega) (ih (by omega))
    rw [show s + (n + 1) * (2 * g + 6) = s + n * (2 * g + 6) + (2 * g + 6) by ring]
    exact h

private theorem w566603 (hG : w767388 G) (hL : w592678 G) (hP : w887255 P t y)
    (hD : D t = 1) (w795580 : w027929 P g) (hH : v319926 P ≤ H) (w152520 : 0 ≤ H) {r : F[X]}
    (hr : v208099 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : v208099 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {n : ℕ}
    (hn : n ≤ g) (M : ℕ) (hM : M ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : v208099 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    v208099 F t y (G^[s + M * (n * (2 * g + 6))] g) (G^[s + M * (n * (2 * g + 6))] g * (1 + H))
      (w950323 D t r n M f) := by
  induction M generalizing s f with
  | zero => simpa [w950323] using hf
  | succ M ih =>
    have h1 := w958730 hG hL hP hD w795580 hH w152520 hr hr' (i := M + 1) hM n hn hs hf
    have h2 := ih (by omega) (show 4 ≤ s + n * (2 * g + 6) by omega) h1
    rw [show s + (M + 1) * (n * (2 * g + 6)) = s + n * (2 * g + 6) + M * (n * (2 * g + 6)) by
      ring]
    exact h2

theorem w605145 : w454655 := by
  intro G hG hL F K _ _ _ _ P t y r D g M H hP hD w795580 hH w152520 hΔ w760243 hrd hM w072802 hrc i j hi hj
  have w504046 : g ≤ G^[4] g := w496146 hG g (Nat.zero_le 4)
  have h4 : 2 * g ≤ G^[4] g := by
    have h1 : G^[1] g ≤ G^[4] g := w496146 hG g (by omega)
    have h2 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Function.iterate_one] at h1
    nlinarith
  have hc1 : (1 : ℝ) ≤ G^[4] g := by exact_mod_cast w169035 hG g (by omega)
  have w014067 : H ≤ G^[4] g * (1 + H) := by nlinarith
  have w504689 : 0 ≤ G^[4] g * (1 + H) := by nlinarith
  have hbase := w053269 (F := F) t y P.discr hΔ i j w504689 (by omega)
    (by have := w795580.1; omega) (w760243.trans w504046) (fun k => (w072802 k).trans w014067)
  have w367731 : v208099 F t y (G^[2] g) (G^[2] g * (1 + H)) (aeval t r) := by
    have hg2 : g ≤ G^[2] g := w496146 hG g (Nat.zero_le 2)
    have w009678 : (1 : ℝ) ≤ G^[2] g := by exact_mod_cast w169035 hG g (by omega)
    exact w529034 t y r (by nlinarith) (hrd.trans hg2) (fun k => (hrc k).trans (by nlinarith))
  have hr := w030856 hG w152520 (show 2 ≤ 4 by omega) w367731
  have w197245 : D (aeval t r) = aeval t (derivative r) := by
    rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
  have hr' := w491490 hG hL hP hD w795580 hH w152520 (s := 2) (by omega) w367731 w367731 _
    (Or.inr (Or.inr w197245.symm))
  have h := w566603 hG hL hP hD w795580 hH w152520 hr hr' w795580.1 M hM (le_refl 4) hbase
  refine w030856 hG w152520 ?_ h
  have w509288 : M * (P.natDegree * (2 * g + 6)) ≤ g * (g * (2 * g + 6)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ w795580.1)
  have w294286 : (g + 2) ^ 4 ≤ (g + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have w724196 : 4 + g * (g * (2 * g + 6)) ≤ (g + 2) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  omega

end w387988.w897473
