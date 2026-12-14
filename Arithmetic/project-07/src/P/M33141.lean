module
public import P.M15303
public import P.M88003

public section

noncomputable section
namespace w387988.w530595
open Polynomial Real w439130.V.w618655 w387988.w897473

namespace w933999

private def w332908 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (G ((n + 2) ^ 4) * (n + 1))

private theorem w288718 (p : ℚ[X][X]) (i k : ℕ) :
    ((Bivariate.swap p).coeff k).coeff i = (p.coeff i).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = k <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

private theorem w039257 (p : ℚ[X][X]) (n : ℕ) :
    (∀ i, (p.coeff i).natDegree ≤ n) ↔ (Bivariate.swap p).natDegree ≤ n := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext i
    rw [w288718, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)
  · intro h i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [← w288718, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), coeff_zero]

private theorem w593265 {p q : ℚ[X][X]} {n : ℕ} (hq : q ∣ p) (hp : p ≠ 0)
    (h : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ i, (q.coeff i).natDegree ≤ n := by
  rw [w039257] at h ⊢
  refine (natDegree_le_of_dvd (map_dvd Bivariate.swap hq) fun h0 => hp ?_).trans h
  exact Bivariate.swap.injective (h0.trans (map_zero _).symm)

private theorem w428668 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := h
  have := hP.leadingCoeff
  rw [leadingCoeff_mul] at this
  exact ⟨⟨q.leadingCoeff, r.leadingCoeff, this, by rw [mul_comm]; exact this⟩, rfl⟩

private theorem v708298 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    0 < q.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero h0]
  have := w428668 hP h
  rw [leadingCoeff, h0] at this
  exact this.map C

private theorem w859065 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ∀ a b : ℚ, Q.evalEval a b = 0 ↔ q.evalEval a b = 0 := by
  obtain ⟨c, hc1⟩ : ∃ c : ℚ[X], c * q.leadingCoeff = 1 := ⟨_, (w428668 hP h).val_inv_mul⟩
  have hcu : IsUnit c := ⟨⟨c, q.leadingCoeff, hc1, by rw [mul_comm]; exact hc1⟩, rfl⟩
  have hc : IsUnit (C c : ℚ[X][X]) := hcu.map C
  refine ⟨C c * q, ?_, (irreducible_isUnit_mul hc).2 hq, hc.mul_left_dvd.2 h, fun a b => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hc1
  · rw [evalEval_mul, evalEval_C, mul_eq_zero, or_iff_right]
    have := (hcu.map (evalRingHom a)).ne_zero
    rwa [coe_evalRingHom] at this

private theorem w188078 {P : ℚ[X][X]} (hP : P.Monic) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (w713276 : T.Nonempty) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧
      T.card ≤ P.natDegree * (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
  set m := UniqueFactorizationMonoid.factors P with hm
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP.ne_zero
  have hcover : ∀ z ∈ T, ∃ q ∈ m, q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := by
    intro z hz
    have h0 := hT z hz
    rw [← hu, evalEval_mul, evalEval_multiset_prod] at h0
    have hu0 : evalEval (z 0 : ℚ) (z 1 : ℚ) (u : ℚ[X][X]) ≠ 0 := by
      have := (u.isUnit.map (evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ))).ne_zero
      rwa [coe_evalEvalRingHom] at this
    obtain ⟨q, hq, w190203⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right hu0))
    exact ⟨q, hq, w190203⟩
  have w795580 : m.card ≤ P.natDegree := by
    have h1 : m.prod.natDegree ≤ P.natDegree := natDegree_le_of_dvd ⟨u, hu.symm⟩ hP.ne_zero
    have h0 : (0 : ℚ[X][X]) ∉ m := fun h => (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
    rw [natDegree_multiset_prod m h0] at h1
    have h2 := Multiset.card_nsmul_le_sum (s := m.map natDegree) (a := 1) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact v708298 hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
        (UniqueFactorizationMonoid.irreducible_of_factor q hq))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨z, hz⟩ := w713276
  obtain ⟨q₀, hq₀, -⟩ := hcover z hz
  obtain ⟨q, hq, hmax⟩ := m.toFinset.exists_max_image
    (fun q => (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card) ⟨q₀, Multiset.mem_toFinset.2 hq₀⟩
  rw [Multiset.mem_toFinset] at hq
  obtain ⟨Q, w544475, hQi, hQP, hQz⟩ := w859065 hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  refine ⟨Q, w544475, hQi, hQP, ?_⟩
  rw [Finset.filter_congr fun z _ => hQz (z 0 : ℚ) (z 1 : ℚ)]
  calc T.card ≤ (m.toFinset.biUnion fun q => T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨q', hq', w944487⟩ := hcover z hz
        exact Finset.mem_biUnion.2 ⟨q', Multiset.mem_toFinset.2 hq', Finset.mem_filter.2 ⟨hz, w944487⟩⟩
    _ ≤ ∑ q ∈ m.toFinset, (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := Finset.card_biUnion_le
    _ ≤ m.toFinset.card • (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ P.natDegree * (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le m).trans w795580)

private theorem w694040 {Q : ℚ[X][X]} {n m : ℕ} (h : w027929 Q n) (hnm : n ≤ m) : w027929 Q m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem w110654 {Q : ℚ[X][X]} {J J' : ℝ} {T : Finset (Fin 2 → ℤ)} (h : w756211 Q J T) (w513829 : J ≤ J') :
    w756211 Q J' T :=
  fun z hz => ⟨fun i => ((h z hz).1 i).trans (exp_le_exp.2 w513829), (h z hz).2⟩

private theorem w111116 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : w868847 S d a A B) : w868847 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem w131132 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : w993515 S d a T) : w993515 S d b T := by
  obtain ⟨A, B, p, r, α, β, E, hf, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179, w206190⟩ := h
  exact ⟨A, B, p, r, α, β, E, w111116 hab hf, h1, h2, h3, h4, h5.trans hab, w911673.trans hab, h7, w376869, w004267,
    w754179.trans hab, w206190⟩

private theorem w892131 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : w662390 S d a T) : w662390 S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, w111116 hab hf, w111116 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem v315885 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem w728256 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) :=
  (hG.v269580 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

private theorem w056283 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : G ((n + 2) ^ 4) ≤ w332908 G n :=
  hG.1 (((hG.v269580 _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))))

private theorem w619860 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : G (n + 1) ≤ w332908 G n :=
  hG.1 ((show n + 1 ≤ (n + 2) ^ 4 from (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)).trans
    (w728256 hG n))

private theorem w778085 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : 16 * n ^ 3 ≤ w332908 G n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans ((w728256 hG n).trans (hG.v269580 _).le)

private theorem w584136 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : w332908 G n ≤ G^[6] n := by
  have a1 : (n + 2) ^ 4 ≤ G^[2] n := hG.w738684 (i := 1) (by simpa using (hG.v269580 n).le)
    (by have := hG.w188650 n; simp only [Function.iterate_one]; omega)
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.v073861 a1
  have a3 : n + 1 ≤ G^[3] n := by have := hG.w877084 3 n; omega
  have w560602 : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := hG.v904578 a2 a3
  exact (hG.v073861 w560602).trans (hG.w324033 (by norm_num) le_rfl)

private theorem w838713 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : n * w332908 G n ≤ G^[7] n :=
  hG.v904578 (hG.w016201 6 n) (w584136 hG n)

private theorem w888294 {n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (w513829 : 0 ≤ J) (h : T.card ≤ B) :
    w333054 (fun _ => B) n J T := by
  left
  calc (T.card : ℝ) ≤ B := by exact_mod_cast h
    _ ≤ B * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (by positivity))

private theorem w247473 {G : ℕ → ℕ} {m n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (w513829 : 0 ≤ J)
    (h : w333054 G m J T) (hnm : n ≤ m) (hB : G m ≤ B) : w333054 (fun _ => B) n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    refine h.trans (mul_le_mul (by exact_mod_cast hB) (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left w513829 (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · right
    refine ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hB), fun i => (hp i).trans hB, fun x hx => ?_⟩
    obtain ⟨s, hs1, w344415⟩ := hs x hx
    exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) w513829)), w344415⟩

private theorem w925136 {G' : ℕ → ℕ} {n B : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (w513829 : 0 ≤ J)
    (h : w333054 (fun _ => B) n J T₀) (hsub : T₀ ⊆ T) (hcard : T.card ≤ n * T₀.card) (h1 : n * B ≤ G' n)
    (h2 : B ≤ G' n) : w333054 G' n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    calc (T.card : ℝ) ≤ n * T₀.card := by exact_mod_cast hcard
      _ ≤ n * (B * exp (J / (n + 1))) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((n * B : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
      _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (exp_pos _).le
  · right
    refine ⟨p, T', hT'.trans hsub, ?_, fun i => (hp i).trans h2, fun x hx => ?_⟩
    · calc T.card ≤ n * T₀.card := hcard
        _ ≤ n * (B * T'.card) := Nat.mul_le_mul_left _ hc
        _ = n * B * T'.card := by ring
        _ ≤ G' n * T'.card := Nat.mul_le_mul_right _ h1
    · obtain ⟨s, hs1, w344415⟩ := hs x hx
      exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) w513829)), w344415⟩

private theorem w482767 {D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop}
    (mono : ∀ {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}, a ≤ b → D S d a T →
      D S d b T)
    {G : ℕ → ℕ} (hG : w767388 G) (w973558 : w023300 G D) (count : w239489 G D) {n : ℕ} {J : ℝ} (w513829 : 1 ≤ J)
    {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (hm : Q.Monic) (hi : Irreducible Q) (hd : w027929 Q n)
    (hz : w756211 Q J T) (hD : D (k := AlgebraicClosure ℚ) (fun _ => True) Q.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ w332908 G n * exp (J / (n + 1)) := by
  obtain ⟨F, _, _, hF, hDF⟩ := w973558 Q.natDegree ((n + 2) ^ 4) J T (hd.1.trans (v315885 n)) w513829
    (fun z w650175 => (hz z w650175).1) hD
  have w523915 := w728256 hG n
  have h1 : 1 ≤ G ((n + 2) ^ 4) := by have := hG.w188650 ((n + 2) ^ 4); omega
  have w860464 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by exact_mod_cast h1
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have w536068 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.v707039 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) := w536068.trans hF'
  have hJ1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have w303204 : J ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := (v315885 n).trans w523915
  have hc := count (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * J) Q T F hJ1 hm hi (w694040 hd hn)
    (w110654 hz w303204) ⟨hF.1.trans hF', hF.2⟩ (mono h2 hDF)
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

private theorem w703733 (branch : w152914) (w045661 : w910153) (w301892 : w583915)
    (fraction : w172633) (w246361 : w964732) (w036567 : w093950) (common : w957346)
    {G : ℕ → ℕ} (hG : w767388 G) (high : w174758 G) (w533915 : w023300 G w993515)
    (w918358 : w023300 G w662390) (polynomial : w797994 G) (w678114 : w239489 G w993515)
    (w503285 : w239489 G w662390) {n : ℕ} {J : ℝ} (w513829 : 1 ≤ J) {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : w027929 Q n) (hz : w756211 Q J T) :
    w333054 (fun _ => w332908 G n) n J T := by
  have w632629 : 0 ≤ J := by linarith
  have hpos : 0 < Q.natDegree := v708298 hm dvd_rfl hi
  by_cases w523213 : ∀ z ∈ T, (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0
  · refine w888294 w632629 (le_trans ?_ (w778085 hG n))
    have w713276 : derivative Q ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative Q).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (Fin 2 → ℤ)) ⊆ {z : Fin 2 → ℤ | Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧
        (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0} := fun z w650175 => ⟨(hz z w650175).2, w523213 z w650175⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n Q (derivative Q) hm hi hd w713276 hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at w523213
  obtain ⟨z, w650175, w333658⟩ := w523213
  obtain ⟨K, _, _, t, y, w245098⟩ := w439130.w979832.w569116.w036865 Q hi hpos
  obtain ⟨w459568, ι, hι⟩ := branch K Q t y (z 0 : ℚ) (z 1 : ℚ) hm w245098 (hz z w650175).2 w333658
  by_cases hg : 2 ≤ w387988.w897473.w236986 ℚ K
  · refine w888294 w632629 (le_trans ?_ (w619860 hG n))
    have w181343 := high n ℚ K Q t y w459568 hg w245098 hd hm.isPrimitive
    rw [Module.finrank_self] at w181343
    have hsub : (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) '' ↑T ⊆ {p : ℚ × ℚ | Q.evalEval p.1 p.2 = 0} := by
      rintro _ ⟨z, w650175, rfl⟩
      exact (hz z w650175).2
    have hinj : Set.InjOn (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) ↑T := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq, Int.cast_inj] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2
    have h := Set.encard_le_encard hsub
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans w181343
  have hV : ∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, w240716 ι j f := by
    intro j
    obtain ⟨V, h1, h2⟩ := w045661 K Q t y (z 0 : ℚ) (z 1 : ℚ) ι hm w245098 (hz z w650175).2 w333658 w459568 hι j
    exact ⟨V, by omega, h2⟩
  have w385467 := (w301892 K ι w459568 hV).elim
    (w246361 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm w245098 w459568 hd hι hz)
    (w036567 fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm w245098 w459568 hd hι hz)
  rcases w385467 with hp | hu | hc
  · exact w247473 w632629 (polynomial _ J Q T w513829 hm (w694040 hd (v315885 n)) hz hp) (v315885 n)
      (w056283 hG n)
  · exact Or.inl (w482767 (D := w993515) w131132 hG w533915 w678114 w513829 hm hi hd hz hu)
  · exact Or.inl (w482767 (D := w662390) w892131 hG w918358 w503285 w513829 hm hi hd hz hc)

end w933999

open w933999 in
theorem w091845 (branch : w152914) (w045661 : w910153) (w301892 : w583915)
    (fraction : w172633) (w246361 : w964732) (w036567 : w093950) (common : w957346)
    (G G' : ℕ → ℕ) (hG : w439130.V.w618655.Lift G G') (high : w387988.w897473.w174758 G)
    (w533915 : w023300 G w993515) (w918358 : w023300 G w662390) (polynomial : w797994 G)
    (w678114 : w239489 G w993515) (w503285 : w239489 G w662390) : w933999 G' := by
  intro n J P T w513829 hP hd hz
  have w632629 : (0 : ℝ) ≤ J := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · left
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, w544475, hQi, hQP, hcard⟩ := w188078 hP (fun z w650175 => (hz z w650175).2) hT
  have w308868 : w027929 Q n :=
    ⟨(natDegree_le_of_dvd hQP hP.ne_zero).trans hd.1, w593265 hQP hP.ne_zero hd.2⟩
  have w500641 : w756211 Q J (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) := fun z w650175 => by
    rw [Finset.mem_filter] at w650175
    exact ⟨(hz z w650175.1).1, w650175.2⟩
  exact w925136 w632629 (w703733 branch w045661 w301892 fraction w246361 w036567 common hG.1 high
    w533915 w918358 polynomial w678114 w503285 w513829 w544475 hQi w308868 w500641) (Finset.filter_subset _ _)
    (hcard.trans (Nat.mul_le_mul_right _ hd.1)) (hG.le (w838713 hG.1 n) (by norm_num))
    (hG.le (w584136 hG.1 n) (by norm_num))

end w387988.w530595
