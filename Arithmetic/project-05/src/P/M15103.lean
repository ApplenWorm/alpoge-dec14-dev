module
public import P.M62941

@[expose] public section

namespace w387988.w206840

open Polynomial w439130.V.w618655

private theorem w551011 {K c m n : ℕ} (hK : 2 ≤ K) (hmn : m ≤ n) (hc : c ≤ 2 ^ (n - m)) :
    c * K ^ m ≤ K ^ n := by
  rw [← Nat.sub_add_cancel hmn, pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK _))

private theorem w547259 {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : w684569 (K ^ e) 0 :=
  ⟨by simp, by simpa using Nat.one_le_pow e K hK⟩

private theorem w216240 {g : ℕ} {q : ℚ} (h : w684569 g q) : w684569 g |q| := by
  rcases abs_choice q with hq | hq <;> rw [hq]
  exacts [h, h.v480196]

private theorem w074104 {ι : Type*} {K a : ℕ} (hK : 2 ≤ K) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, w684569 (K ^ a) (f i)) :
    w684569 (K ^ ((a + 1) * s.card)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w684569]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    calc 2 * K ^ a * K ^ ((a + 1) * s.card) ≤ K * K ^ a * K ^ ((a + 1) * s.card) := by gcongr
      _ = K ^ ((a + 1) * (s.card + 1)) := by ring

private theorem w912271 {K a b n e : ℕ} (hK : 2 ≤ K) {p q : ℚ[X]}
    (hp : ∀ k, w684569 (K ^ a) (p.coeff k)) (hq : ∀ k, w684569 (K ^ b) (q.coeff k))
    (hn : p.natDegree + q.natDegree ≤ n) (he : (a + b + 1) * (n + 1) ≤ e) (k : ℕ) :
    w684569 (K ^ e) ((p * q).coeff k) := by
  by_cases hk : k ≤ n
  · rw [coeff_mul]
    have hs := w074104 (a := a + b) hK (Finset.HasAntidiagonal.antidiagonal k)
      (f := fun x => p.coeff x.1 * q.coeff x.2)
      fun x _ => by simpa [pow_add] using (hp x.1).mul (hq x.2)
    rw [Finset.Nat.card_antidiagonal] at hs
    exact hs.mono (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans he))
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    exact w547259 (by omega) e

private def w082416 (q₀ q₁ : ℚ) : ℚ × ℚ :=
  ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2)

private theorem w929462 {u : ℂ} {q₀ q₁ : ℚ} (h₀ : ‖u‖ = q₀) (h₁ : ‖u - 1‖ = q₁) :
    ((w082416 q₀ q₁).1 : ℝ) = u.re ∧ ((w082416 q₀ q₁).2 : ℝ) = u.im ^ 2 := by
  have e₀ := Complex.sq_norm u
  have e₁ := Complex.sq_norm (u - 1)
  rw [h₀, Complex.normSq_apply] at e₀
  rw [h₁, Complex.normSq_apply] at e₁
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at e₁
  have w795422 : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = u.re := by linear_combination (e₀ - e₁) / 2
  simp only [w082416]
  push_cast
  exact ⟨w795422, by linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + u.re) * w795422⟩

private theorem w569747 {K : ℕ} (hK : 2 ≤ K) {q₀ q₁ : ℚ} (h₀ : w684569 K q₀)
    (h₁ : w684569 K q₁) :
    w684569 (K ^ 8) (w082416 q₀ q₁).1 ∧ w684569 (K ^ 19) (w082416 q₀ q₁).2 := by
  have two : w684569 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  have one : w684569 1 (1 : ℚ) := ⟨by norm_num, by norm_num⟩
  have ha : w684569 (K ^ 8) ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) :=
    ((((h₀.pow 2).v121055 (h₁.pow 2)).add one).v964276 two).mono <| by
      calc 2 * (2 * K ^ 2 * K ^ 2) * 1 * 2 = 8 * K ^ 4 := by ring
        _ ≤ K ^ 8 := w551011 hK (by norm_num) (by norm_num)
  refine ⟨ha, ((h₀.pow 2).v121055 (ha.pow 2)).mono ?_⟩
  calc 2 * K ^ 2 * (K ^ 8) ^ 2 = 2 * K ^ 18 := by ring
    _ ≤ K ^ 19 := w551011 hK (by norm_num) (by     norm_num)

private noncomputable def w739290 (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem w580667 (p : ℚ × ℚ) : (w739290 p).Monic := by
  unfold w739290
  monicity!

private theorem w829016 (p : ℚ × ℚ) : (w739290 p).natDegree = 2 := by
  unfold w739290
  compute_degree!

private theorem w509963 {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (w739290 p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [w829016]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [w739290] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem w612370 : Function.Injective w739290 := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [w739290, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem w460705 {K : ℕ} (hK : 2 ≤ K) {p : ℚ × ℚ}
    (ha : w684569 (K ^ 8) p.1) (hc : w684569 (K ^ 19) p.2) (k : ℕ) :
    w684569 (K ^ 36) ((w739290 p).coeff k) := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 ^ 2 + p.2 := ⟨_, rfl⟩
  have h : w739290 p = X ^ 2 + C (-(2 * p.1)) * X + C d := by
    simp only [w739290, hd, map_add, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1 : 1 ≤ K ^ 36 := Nat.one_le_pow _ _ (by omega)
  have two : w684569 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  rcases k with _ | _ | _ | k <;> simp only [h, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    <;> norm_num
  · rw [hd]
    refine ((ha.pow 2).add hc).mono ?_
    calc 2 * (K ^ 8) ^ 2 * K ^ 19 = 2 * K ^ 35 := by ring
      _ ≤ K ^ 36 := w551011 hK (by norm_num) (by      norm_num)
  · exact (two.mul ha).v480196.mono (w551011 hK (by norm_num) (by norm_num))
  · exact ⟨by simpa using h1, by simpa using h1⟩
  · exact w547259 (by omega) 36

private theorem w541441 {z z₀ : ℂ} (w795422 : z.re = z₀.re)
    (w588651 : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 w588651 with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext w795422 h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using w795422)
      (by simpa using h)))

theorem w228779 : w521176 := by
  classical
  intro G G' hL w167878 g S hS h0 h1 w hw w945463 z w055033 w967849
  have hK : 2 ≤ G^[2] g := le_trans (by norm_num) (hL.1.w397981 g)
  have key : ∀ j, ∃ p : ℚ × ℚ, (w684569 (G^[2] g ^ 8) p.1 ∧ w684569 (G^[2] g ^ 19) p.2) ∧
      (p.1 : ℝ) = (w j).re ∧ (p.2 : ℝ) = (w j).im ^ 2 := by
    intro j
    obtain ⟨q₀, hb₀, hq₀⟩ := ((w945463 j).2.2.1).mono (hL.1.w016201 2 g)
    obtain ⟨q₁, hb₁, hq₁⟩ := ((w945463 j).2.2.2).mono (hL.1.w016201 2 g)
    rw [Complex.dist_eq, sub_zero] at hq₀
    rw [Complex.dist_eq] at hq₁
    exact ⟨w082416 q₀ q₁, w569747 hK hb₀ hb₁, w929462 hq₀ hq₁⟩
  choose P hPb w664007 w049330 using key
  have w423081 : ∀ p ∈ Finset.univ.image P, (Finset.univ.filter (P · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card_of_injOn w (t := {w j₀, (starRingEnd ℂ) (w j₀)}) ?_
      hw.injOn).trans Finset.card_le_two
    intro j hj
    have hj' : P j = P j₀ := (Finset.mem_filter.1 hj).2
    exact w541441 (by rw [← w664007, ← w664007, hj'])
      (by rw [← w049330, ← w049330, hj'])
  have h3 : 3 ≤ (Finset.univ.image P).card := by
    have := Finset.card_le_mul_card_image Finset.univ 2 w423081
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨V, w069016, w599953⟩ := Finset.exists_subset_card_eq h3
  have w685455 : ∀ p ∈ V, ∃ j, P j = p := fun p hp ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (w069016 hp)
    exact ⟨j, hj⟩
  have hirr : ∀ p ∈ V, Irreducible (w739290 p) := by
    intro p hp
    obtain ⟨j, rfl⟩ := w685455 p hp
    refine w509963 ?_
    have : (0 : ℝ) < ((P j).2 : ℝ) := by
      rw [w049330]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (w945463 j).2.1).symm
    exact_mod_cast this
  have hcoeff : ∀ p ∈ V, ∀ k, w684569 (G^[2] g ^ 36) ((w739290 p).coeff k) := by
    intro p hp
    obtain ⟨j, rfl⟩ := w685455 p hp
    exact w460705 hK (hPb j).1 (hPb j).2
  set f := ∏ p ∈ V, w739290 p with hf
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ w713276 ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ w713276 (w612370 ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (w580667 p)
      (w580667 q) hd ?_).symm
    rw [w829016, w829016]
  have w795580 : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ w580667 p]
    simp [w829016, w599953]
  have w911730 : ∀ k, w684569 (G^[2] g ^ 2814) (f.coeff k) := by
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 w599953
    have hmem : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∧ p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∧
        p₃ ∈ ({p₁, p₂, p₃} : Finset _) := by simp
    rw [hf, Finset.prod_insert (by simp [h₁₂, h₁₃]), Finset.prod_insert (by simp [h₂₃]),
      Finset.prod_singleton]
    refine w912271 (n := 6) hK (hcoeff _ hmem.1)
      (w912271 (n := 4) (e := 365) hK (hcoeff _ hmem.2.1) (hcoeff _ hmem.2.2)
        (by simp [w829016]) (by norm_num)) ?_ (by norm_num)
    rw [w829016]
    have := natDegree_mul_le (p := w739290 p₂) (q := w739290 p₃)
    rw [w829016, w829016] at this
    omega
  obtain ⟨q₀, hq₀⟩ := hS z w055033 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z w055033 1 h1
  rw [sub_zero] at hq₀
  set x := (w082416 q₀ q₁).1
  have hxre : (x : ℝ) = z.re := (w929462 hq₀ hq₁).1
  have hsq : IsSquare (f.eval x) := by
    rw [hf, eval_prod]
    refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
    obtain ⟨j, rfl⟩ := w685455 p hp
    obtain ⟨t, ht⟩ := hS z w055033 (w j) (w945463 j).1
    refine ⟨t, ?_⟩
    have e := Complex.sq_norm (z - w j)
    rw [ht, Complex.normSq_apply] at e
    simp only [Complex.sub_re, Complex.sub_im, w967849] at e
    apply Rat.cast_injective (α := ℝ)
    simp only [w739290, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    push_cast
    rw [hxre, w664007, w049330]
    linear_combination -e
  obtain ⟨y, hy⟩ := hsq
  have hxb := w167878 _ f hsep w795580 w911730 x y (by rw [hy, sq])
  have hz : z = ((x : ℝ) : ℂ) := Complex.ext (by simp [hxre]) (by simp [w967849])
  have w378092 : G (G^[2] g ^ 2814) ≤ G^[5] g :=
    hL.1.v073861 (hL.1.v049081 (hL.1.w324033 (by norm_num) le_rfl)
      (le_trans (by norm_num) (hL.1.w001703 g)))
  have w684102 : 2 * G (G^[2] g ^ 2814) * 1 ≤ G^[6] g := by
    rw [mul_one]
    exact hL.1.v904578 (hL.1.up (le_trans (by norm_num) (hL.1.w397981 g)) (by norm_num)) w378092
  refine ⟨⟨|x|, (w216240 hxb).mono (hL.le w378092 (by norm_num)), ?_⟩,
    ⟨|x - 1|, (w216240 (hxb.v121055 (⟨by norm_num, by norm_num⟩ : w684569 1 1))).mono
      (hL.le w684102 (by norm_num)), ?_⟩⟩
  · rw [hz, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  · rw [hz, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    push_cast
    rfl

end w387988.w206840
