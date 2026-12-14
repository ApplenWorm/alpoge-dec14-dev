import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Norm

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

private lemma w369688 (p : Polynomial Ω) (k : ℕ) : b (p.coeff k) ≤ w902116 b p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [notMem_support_iff.mp hk, map_zero]
    exact zero_le

private lemma w018065 (p : Polynomial Ω) (s : ℝ≥0) : w902116 b p ≤ s ↔ ∀ k, b (p.coeff k) ≤ s :=
  ⟨fun h k => (w369688 b p k).trans h, fun h => Finset.sup_le fun k _ => h k⟩

private lemma w954502 (p : Polynomial Ω) : ∃ k, w902116 b p = b (p.coeff k) := by
  rcases p.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, ?_⟩
    simp [w902116, support_eq_empty.mp h]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ h (fun k => b (p.coeff k))
    exact ⟨k, hk⟩

private lemma w677647 (p : Polynomial Ω) : w902116 b p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext k
    rw [coeff_zero]
    exact b.zero_iff.mp (le_antisymm ((w018065 b p 0).mp h.le k) (zero_le))
  · rintro rfl
    simp [w902116]

private lemma w440680 (p q : Polynomial Ω) : w902116 b (p + q) ≤ max (w902116 b p) (w902116 b q) :=
  (w018065 b _ _).mpr fun k => by
    rw [coeff_add]
    exact (b.map_add _ _).trans (max_le_max (w369688 b p k) (w369688 b q k))

private lemma w805640 (c : Ω) : w902116 b (C c) = b c := by
  by_cases hc : c = 0
  · simp [w902116, hc]
  · simp [w902116, support_C hc]

private lemma w203874 (c : Ω) : w902116 b (X - C c) = max 1 (b c) := by
  have h0 : (X - C c : Polynomial Ω).coeff 0 = -c := by simp
  have h1 : (X - C c : Polynomial Ω).coeff 1 = 1 := by simp
  apply le_antisymm
  · refine (w018065 b _ _).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [h0, Valuation.map_neg]
      exact le_max_right _ _
    · rw [h1, map_one]
      exact le_max_left _ _
    · have : (X - C c : Polynomial Ω).coeff (k + 2) = 0 := by simp [coeff_X]
      rw [this, map_zero]
      exact zero_le
  · refine max_le ?_ ?_
    · have h := w369688 b (X - C c) 1
      rwa [h1, map_one] at h
    · have h := w369688 b (X - C c) 0
      rwa [h0, Valuation.map_neg] at h

private lemma w480716 (p : Polynomial Ω) (c : Ω) (hc : b c ≤ 1) : b (p.eval c) ≤ w902116 b p := by
  rw [eval_eq_sum_range]
  refine b.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow]
  calc b (p.coeff k) * b c ^ k ≤ w902116 b p * 1 :=
        mul_le_mul' (w369688 b p k) (pow_le_one₀ (zero_le) hc)
    _ = w902116 b p := mul_one _

private lemma w129763 (p q : Polynomial Ω) : w902116 b (p * q) ≤ w902116 b p * w902116 b q :=
  (w018065 b _ _).mpr fun n => by
    rw [coeff_mul]
    refine b.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (w369688 b p _) (w369688 b q _)

private lemma w063467 (p : Polynomial Ω) :
    ∃ i, b (p.coeff i) = w902116 b p ∧ ∀ k < i, b (p.coeff k) < w902116 b p := by
  have h : ∃ i, b (p.coeff i) = w902116 b p := (w954502 b p).imp fun _ h => h.symm
  exact ⟨Nat.find h, Nat.find_spec h,
    fun k hk => lt_of_le_of_ne (w369688 b p k) (Nat.find_min h hk)⟩

private lemma w011545 (p q : Polynomial Ω) : w902116 b (p * q) = w902116 b p * w902116 b q := by
  refine le_antisymm (w129763 b p q) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp [w902116]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [w902116]
  have hp' : 0 < w902116 b p := pos_iff_ne_zero.mpr fun h => hp ((w677647 b p).mp h)
  have hq' : 0 < w902116 b q := pos_iff_ne_zero.mpr fun h => hq ((w677647 b q).mp h)
  obtain ⟨i, hi, hi'⟩ := w063467 b p
  obtain ⟨j, hj, hj'⟩ := w063467 b q
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  have w220781 : b (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), p.coeff x.1 * q.coeff x.2) <
      w902116 b p * w902116 b q := by
    refine b.map_sum_lt (mul_pos hp' hq').ne' fun x hx => ?_
    obtain ⟨w713276, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    rcases lt_or_ge x.1 i with h | h
    · calc b (p.coeff x.1) * b (q.coeff x.2) ≤ b (p.coeff x.1) * w902116 b q :=
            mul_le_mul_of_nonneg_left (w369688 b q _) zero_le
        _ < w902116 b p * w902116 b q := mul_lt_mul_of_pos_right (hi' _ h) hq'
    · have h2 : x.2 < j := by
        rcases h.lt_or_eq with h | h
        · omega
        · exact absurd (Prod.ext h.symm (by simp; omega)) w713276
      calc b (p.coeff x.1) * b (q.coeff x.2) ≤ w902116 b p * b (q.coeff x.2) :=
            mul_le_mul_of_nonneg_right (w369688 b p _) zero_le
        _ < w902116 b p * w902116 b q := mul_lt_mul_of_pos_left (hj' _ h2) hp'
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
    (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) hmem
  calc w902116 b p * w902116 b q = b (p.coeff i * q.coeff j) := by rw [map_mul, hi, hj]
    _ = b ((p * q).coeff (i + j)) := by
        rw [coeff_mul, ← hsplit]
        exact (Valuation.map_add_eq_of_lt_left b (by rwa [map_mul,  hi, hj])).symm
    _ ≤ w902116 b (p * q) := w369688 b _ _

end Norm

section Red

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0)

private lemma w251361 (w573381 : w338792 L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (w573381.const l hl).le

private lemma w617770 (w573381 : w338792 L b) (l : L) (h : b (algebraMap L Ω l) < 1) :
    l = 0 := by
  by_contra hl
  exact h.ne (w573381.const l hl)

private lemma w663816 (w573381 : w338792 L b) {x : Ω} {l : L}
    (h : b (x - algebraMap L Ω l) < 1) : b x ≤ 1 := by
  have e : x = (x - algebraMap L Ω l) + algebraMap L Ω l := by ring
  rw [e]
  exact (b.map_add _ _).trans (max_le h.le (w251361 b w573381 l))

private lemma w407181 {x y : Ω} {l m : L} (h : b (x - algebraMap L Ω l) < 1)
    (h' : b (y - algebraMap L Ω m) < 1) : b (x + y - algebraMap L Ω (l + m)) < 1 := by
  have e : x + y - algebraMap L Ω (l + m) = (x - algebraMap L Ω l) + (y - algebraMap L Ω m) := by
    rw [map_add]; ring
  rw [e]
  exact (b.map_add _ _).trans_lt (max_lt h h')

private lemma w652226 (w573381 : w338792 L b) {x y : Ω} {l m : L}
    (h : b (x - algebraMap L Ω l) < 1) (h' : b (y - algebraMap L Ω m) < 1) :
    b (x * y - algebraMap L Ω (l * m)) < 1 := by
  have e : x * y - algebraMap L Ω (l * m) =
      (x - algebraMap L Ω l) * y + algebraMap L Ω l * (y - algebraMap L Ω m) := by
    rw [map_mul]; ring
  rw [e]
  refine (b.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_of_le_one_right zero_le (w663816 b w573381 h')).trans_lt h
  · exact (mul_le_of_le_one_left zero_le (w251361 b w573381 l)).trans_lt h'

variable (L) in
private def w210319 (w573381 : w338792 L b) : Subring (Polynomial Ω × Polynomial L) where
  carrier := {x | w781595 b x.1 x.2}
  mul_mem' {x y} hx hy k := by
    have hx : w781595 b x.1 x.2 := hx
    have hy : w781595 b y.1 y.2 := hy
    show b ((x.1 * y.1).coeff k - algebraMap L Ω ((x.2 * y.2).coeff k)) < 1
    rw [coeff_mul, coeff_mul, map_sum, ← Finset.sum_sub_distrib]
    exact b.map_sum_lt one_ne_zero fun z _ => w652226 b w573381 (hx z.1) (hy z.2)
  one_mem' k := by
    show b ((1 : Polynomial Ω).coeff k - algebraMap L Ω ((1 : Polynomial L).coeff k)) < 1
    rw [coeff_one, coeff_one]
    split_ifs <;> simp
  add_mem' {x y} hx hy k := by
    have hx : w781595 b x.1 x.2 := hx
    have hy : w781595 b y.1 y.2 := hy
    show b ((x.1 + y.1).coeff k - algebraMap L Ω ((x.2 + y.2).coeff k)) < 1
    rw [coeff_add, coeff_add]
    exact w407181 b (hx k) (hy k)
  zero_mem' k := by
    show b ((0 : Polynomial Ω).coeff k - algebraMap L Ω ((0 : Polynomial L).coeff k)) < 1
    simp
  neg_mem' {x} hx k := by
    have hx : w781595 b x.1 x.2 := hx
    show b ((-x.1).coeff k - algebraMap L Ω ((-x.2).coeff k)) < 1
    rw [coeff_neg, coeff_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hx k

private lemma w770571 (w573381 : w338792 L b) (p : Polynomial Ω) (hp : w902116 b p ≤ 1) :
    ∃ p' : Polynomial L, w781595 b p p' := by
  have hc : ∀ k, ∃ l : L, b (p.coeff k - algebraMap L Ω l) < 1 :=
    fun k => w573381.residue _ ((w369688 b p k).trans hp)
  choose f hf using hc
  refine ⟨∑ k ∈ p.support, monomial k (f k), fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hk
  · exact hf k
  · rw [notMem_support_iff.mp hk]
    simp

private lemma w790602 (w573381 : w338792 L b) (p : Polynomial Ω) (p' p'' : Polynomial L) (h' : w781595 b p p')
    (h'' : w781595 b p p'') : p' = p'' := by
  ext k
  have hlt : b (algebraMap L Ω (p'.coeff k - p''.coeff k)) < 1 := by
    have e : algebraMap L Ω (p'.coeff k - p''.coeff k) =
        (p.coeff k - algebraMap L Ω (p''.coeff k)) - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      rw [map_sub]; ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt (h'' k) (h' k))
  exact sub_eq_zero.mp (w617770 b w573381 _ hlt)

private lemma w006685 (w573381 : w338792 L b) (p : Polynomial Ω) (p' : Polynomial L) (h : w781595 b p p') :
    w902116 b p ≤ 1 ∧ (p' = 0 ↔ w902116 b p < 1) := by
  refine ⟨(w018065 b p 1).mpr fun k => w663816 b w573381 (h k), ?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := w954502 b p
    rw [hk]
    simpa using h k
  · intro hlt
    ext k
    rw [coeff_zero]
    refine w617770 b w573381 _ ?_
    have e : algebraMap L Ω (p'.coeff k) = p.coeff k - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt ((w369688 b p k).trans_lt hlt) (h k))

private lemma w675409 (p' : Polynomial L) : w781595 b (p'.map (algebraMap L Ω)) p' :=
  fun k => by simp

private lemma w059169 (w573381 : w338792 L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : w781595 b p p')
    (hq : w781595 b q q') : w781595 b (p + q) (p' + q') :=
  (w210319 L b w573381).add_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma w738504 (w573381 : w338792 L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : w781595 b p p')
    (hq : w781595 b q q') : w781595 b (p * q) (p' * q') :=
  (w210319 L b w573381).mul_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma w646794 (w573381 : w338792 L b) (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω))
    (m' : Matrix (Fin d) (Fin d) (Polynomial L)) (h : ∀ i j, w781595 b (m i j) (m' i j)) :
    w781595 b m.det m'.det := by
  let S := w210319 L b w573381
  let M : Matrix (Fin d) (Fin d) S := fun i j => ⟨(m i j, m' i j), h i j⟩
  have h1 : ((RingHom.fst _ _).comp S.subtype).mapMatrix M = m := by
    ext i j
    rfl
  have h2 : ((RingHom.snd _ _).comp S.subtype).mapMatrix M = m' := by
    ext i j
    rfl
  have e1 := RingHom.map_det ((RingHom.fst _ _).comp S.subtype) M
  have e2 := RingHom.map_det ((RingHom.snd _ _).comp S.subtype) M
  rw [h1] at e1
  rw [h2] at e2
  rw [← e1, ← e2]
  exact M.det.2

private lemma w404124 (w573381 : w338792 L b) (c c' : Ω) (h : b c < b c') :
    ∃ e, b c < b e ∧ b e < b c' := by
  have hc' : c' ≠ 0 := fun h0 => by simp [h0] at h
  have w961421 : 0 < b c' := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc')
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨s, hs0, hs1⟩ := w573381.small
    refine ⟨c' * s, ?_, ?_⟩
    · rw [map_zero, map_mul]
      exact mul_pos w961421 (pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hs0))
    · rw [map_mul]
      exact mul_lt_of_lt_one_right w961421 hs1
  · have := w573381.closed
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (c * c') (n := 2) (by norm_num)
    have hb : b e ^ 2 = b c * b c' := by rw [← map_pow, he, map_mul]
    have hcp : 0 < b c := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc)
    refine ⟨e, ?_, ?_⟩
    · have hsq : b c ^ 2 < b e ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_left h hcp
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq
    · have hsq : b e ^ 2 < b c' ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_right h w961421
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq

private lemma w736089 (w573381 : w338792 L b) (s : ℝ≥0) (hs : 0 < s) : ∃ c, c ≠ 0 ∧ b c < s := by
  obtain ⟨t, w846707, w038255⟩ := w573381.small
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs w038255
  exact ⟨t ^ n, pow_ne_zero _ w846707, by rwa [map_pow]⟩

end Red

theorem w656583 : w069303 := by
  unfold w069303 w787180
  intro L Ω _ _ _ b w573381
  exact
    { coeff := w369688 b
      w571671 := w954502 b
      zero := w677647 b
      add := w440680 b
      mul := w011545 b
      const := w805640 b
      lin := w203874 b
      eval := w480716 b
      red := w770571 b w573381
      uniq := w790602 b w573381
      size := w006685 b w573381
      lift := w675409 b
      w315292 := w059169 b w573381
      w574632 := w738504 b w573381
      w019863 := w646794 b w573381
      between := w404124 b w573381
      w350050 := w736089 b w573381 }

end w439130.w902588.w984841
