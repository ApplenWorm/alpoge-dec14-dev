import P.M96740
import P.M45434
import P.M40785

namespace w439130.w705092.w823593.w994022

open w439130.w705092.Order w439130.w705092.v256363 Equiv

variable {d : ℕ}

theorem w177463 {π : Perm (Fin d)} {φ φ' : MulAut (v895175 d)} (h : w076961 π φ) (h' : w076961 π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

theorem w857986 : w076961 (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [v394181, v333374]

private theorem w373728 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (w713276 : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem w034913 (π : Perm (Fin d)) : ∃ φ : MulAut (v895175 d), w076961 π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (v394181 P) = v394181 (P.map π.toEmbedding) := by
  refine w748821 d (fun π => ∃ φ : MulAut (v895175 d), w076961 π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (v394181 P) = v394181 (P.map π.toEmbedding)) ⟨1, w857986, fun P _ => ?_⟩ ?_ π
  · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
      ext x
      simp only [Finset.mem_map_equiv]
      exact Iff.rfl
    rw [hP]
    rfl
  · rintro π a b hab hlt ⟨ψ, hψ, w615540⟩
    obtain ⟨φ, hφ⟩ := (w335924 d a b).1 hab
    refine ⟨φ * ψ, ((w335924 d a b).2 φ hφ).2 π ψ hlt hψ, fun P hP => ?_⟩
    have w347292 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
      refine w373728 hab (hP p hp q hq hqp) ?_
      rintro ⟨h1, h2⟩
      have e1 : q = π⁻¹ b := by rw [← h1]; simp
      have e2 : p = π⁻¹ a := by rw [← h2]; simp
      rw [e1, e2] at hqp
      exact lt_asymm hqp hlt
    have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
      intro hb
      rw [Finset.mem_map_equiv] at hb ⊢
      by_contra ha
      have := hP _ hb _ ha hlt
      simp [Perm.mul_apply] at this
      rw [Fin.lt_def] at this
      omega
    rw [MulAut.mul_apply, w615540 P w347292, ((w335924 d a b).2 φ hφ).1 _ hba, Finset.map_map]
    rfl

theorem w295542 (π : Perm (Fin d)) : ∃ φ : MulAut (v895175 d), w076961 π φ :=
  (w034913 π).imp fun _ h => h.1

theorem w563449 {π : Perm (Fin d)} {φ : MulAut (v895175 d)} (h : w076961 π φ) (P : Finset (Fin d))
    (hP : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) : φ (v394181 P) = v394181 (P.map π.toEmbedding) := by
  obtain ⟨ψ, hψ, hc⟩ := w034913 π
  rw [w177463 h hψ]
  exact hc P hP

theorem w160774 {π π' : Perm (Fin d)} {φ φ' : MulAut (v895175 d)} (h : w076961 π φ) (h' : w076961 π' φ')
    (w081924 : w557707 π π') : w076961 (π' * π) (φ' * φ) := by
  choose lift hlift using w295542 (d := d)
  have key : ∀ π' : Perm (Fin d), ∀ π, w557707 π π' → ∀ ψ, w076961 π ψ → w076961 (π' * π) (lift π' * ψ) := by
    refine w748821 d (fun π' => ∀ π, w557707 π π' → ∀ ψ, w076961 π ψ → w076961 (π' * π) (lift π' * ψ))
      ?_ ?_
    · intro π _ ψ hψ
      rw [w177463 (hlift 1) w857986]
      simpa using hψ
    · rintro π' a b hab hlt IH π w081924 ψ hψ
      obtain ⟨φ, hφ⟩ := (w335924 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        w177463 (hlift _) (((w335924 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have w183246 : w557707 π π' := fun p q hpq hinv => by
        refine w373728 hab (by simpa [Perm.mul_apply] using w081924 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := w081924 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((w335924 d a b).2 φ hφ).2 _ _ hlt' (IH π w183246 ψ hψ)
  rw [w177463 h' (hlift π')]
  exact key π' π w081924 φ h

private theorem w687043 {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.filter (· ∈ P ∪ Q) = l.filter (· ∈ P) ++ l.filter (· ∈ Q)
  | [], _ => rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := w687043 h t hl.2
    by_cases ha : a ∈ P
    · have w468052 : a ∉ Q := fun hq => lt_irrefl a (h a ha a hq)
      simp only [List.filter_cons, ha, w468052, Finset.mem_union, true_or, decide_true, ite_true, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.cons.injEq, true_and]
      simpa using ih
    · by_cases hb : a ∈ Q
      · have hnil : t.filter (· ∈ P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxP
          have := h x (by simpa using hxP) a hb
          exact lt_asymm this (hl.1 x hx)
        simp only [List.filter_cons, ha, hb, Finset.mem_union, or_true, decide_true, ite_true,
          decide_false, Bool.false_eq_true, ite_false, hnil, List.nil_append, List.cons.injEq, true_and]
        simpa [hnil] using ih
      · simp only [List.filter_cons, ha, hb, Finset.mem_union, or_self, decide_false, Bool.false_eq_true,
          ite_false]
        simpa using ih

theorem w035396 {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    v394181 (P ∪ Q) = v394181 P * v394181 Q := by
  simp only [v394181, v333374]
  rw [w687043 h _ (List.pairwise_lt_finRange d), List.map_append, List.prod_append]

theorem w671930 (i : Fin d) : v394181 {i} = gen i := by
  have h : (List.finRange d).filter (· ∈ ({i} : Finset (Fin d))) = [i] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
    rfl
  simp only [v394181, v333374, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem w726094 {col : Fin d → ℕ} (hcol : Monotone col) {ρ : Perm (Fin d)}
    (h1 : ∀ i j, col i < col j → ρ i < ρ j) (h2 : ∀ i j, col i = col j → i < j → ρ j < ρ i)
    {φ φ' : MulAut (v895175 d)} (hφ : w076961 ρ φ) (hφ' : w076961 ρ⁻¹ φ') (n : ℕ) :
    w670651 col n ((φ' * φ) ^ n) := by
  have w800715 : ∀ a k, col k ≠ col a → ρ k < ρ a → k < a := by
    intro a k w713276 hlt
    rcases lt_or_gt_of_ne w713276 with h | h
    · by_contra hka
      exact absurd (hcol (not_lt.1 hka)) (not_le.2 h)
    · exact absurd (h1 a k h) (not_lt.2 hlt.le)
  have w170757 : ∀ p q, col q ≠ col p → q < p → col q < col p := fun p q w713276 hqp =>
    lt_of_le_of_ne (hcol hqp.le) w713276
  have hB : ∀ i j, j ∈ v108763 col i ↔ col j = col i := fun i j => by simp [v108763]
  have w674738 : ∀ P : Finset (Fin d), (P.map ρ.toEmbedding).map (ρ⁻¹ : Perm (Fin d)).toEmbedding = P := by
    intro P
    ext x
    simp [Finset.mem_map_equiv, Perm.inv_def]
  have key : ∀ i (J : Finset (Fin d)), J ⊆ v108763 col i → (∀ a ∈ J, ∀ b ∈ v108763 col i, b < a → b ∈ J) →
      (φ' * φ) (v394181 J) = (v394181 (v108763 col i))⁻¹ * v394181 J * v394181 (v108763 col i) ∧
        (φ' * φ) (v394181 (v108763 col i)) = v394181 (v108763 col i) := by
    intro i J hJB w513829
    set B := v108763 col i with w332491
    set J' := B \ J with hJ'
    have w597214 : ∀ j, j ∈ B ↔ col j = col i := hB i
    have w989827 : ∀ a ∈ J, ∀ b ∈ J', a < b := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · exact absurd (h ▸ ha) hb.2
      · exact absurd (w513829 a ha b hb.1 h) hb.2
    have w517688 : B = J ∪ J' := (Finset.union_sdiff_of_subset hJB).symm
    have hsplit : v394181 B = v394181 J * v394181 J' := by rw [w517688]; exact w035396 w989827
    have e1 : φ (v394181 J) = v394181 (J.map ρ.toEmbedding) := w563449 hφ J fun p hp q hq hqp => by
      have w386718 := (w597214 p).1 (hJB hp)
      have w713750 : ¬col q = col i := fun h => hq (w513829 p hp q ((w597214 q).2 h) hqp)
      exact h1 q p (w170757 p q (fun h => w713750 (h.trans w386718)) hqp)
    have w033666 : φ (v394181 B) = v394181 (B.map ρ.toEmbedding) := w563449 hφ B fun p hp q hq hqp => by
      have w386718 := (w597214 p).1 hp
      have w713750 : ¬col q = col i := fun h => hq ((w597214 q).2 h)
      exact h1 q p (w170757 p q (fun h => w713750 (h.trans w386718)) hqp)
    have e2 : v394181 (B.map ρ.toEmbedding) = v394181 (J'.map ρ.toEmbedding) * v394181 (J.map ρ.toEmbedding) := by
      rw [w517688, Finset.map_union, Finset.union_comm]
      refine w035396 ?_
      rintro _ hx _ hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab := w989827 b hb a ha
      have hca : col a = col i := (w597214 a).1 (Finset.mem_sdiff.1 ha).1
      have hcb : col b = col i := (w597214 b).1 (hJB hb)
      simpa using h2 b a (hcb.trans hca.symm) hab
    have w694113 : φ' (v394181 (J'.map ρ.toEmbedding)) = v394181 J' := by
      rw [w563449 hφ' _ ?_, w674738]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hk : k ∉ J' := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      by_cases w892758 : k ∈ B
      · have w492424 : k ∈ J := by
          by_contra h
          exact hk (Finset.mem_sdiff.2 ⟨w892758, h⟩)
        exact w989827 k w492424 a ha
      · have hca : col a = col i := (w597214 a).1 (Finset.mem_sdiff.1 ha).1
        exact w800715 a k (fun h => w892758 ((w597214 k).2 (h.trans hca))) hqp
    have w283132 : φ' (v394181 (B.map ρ.toEmbedding)) = v394181 B := by
      rw [w563449 hφ' _ ?_, w674738]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have w892758 : k ∉ B := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      have hca : col a = col i := (w597214 a).1 ha
      exact w800715 a k (fun h => w892758 ((w597214 k).2 (h.trans hca))) hqp
    have w683407 : v394181 (J.map ρ.toEmbedding) = (v394181 (J'.map ρ.toEmbedding))⁻¹ * v394181 (B.map ρ.toEmbedding) := by
      rw [e2]; group
    refine ⟨?_, ?_⟩
    · rw [MulAut.mul_apply, e1, w683407, map_mul, map_inv, w694113, w283132, hsplit]
      group
    · rw [MulAut.mul_apply, w033666, w283132]
  have hgen : ∀ i, (φ' * φ) (gen i) = (v394181 (v108763 col i))⁻¹ * gen i * v394181 (v108763 col i) ∧
      (φ' * φ) (v394181 (v108763 col i)) = v394181 (v108763 col i) := by
    intro i
    set w585370 := (v108763 col i).filter (· < i)
    set w153466 := (v108763 col i).filter (· ≤ i)
    have hi : i ∈ v108763 col i := (hB i i).2 rfl
    have hJ2 : w153466 = w585370 ∪ {i} := by
      ext j
      simp only [w585370, w153466, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr h
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨hj, h.le⟩
        · exact ⟨hi, le_rfl⟩
    have w009678 : v394181 w153466 = v394181 w585370 * gen i := by
      rw [hJ2, w035396, w671930]
      intro p hp q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact (Finset.mem_filter.1 hp).2
    have w456038 := key i w585370 (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.trans (Finset.mem_filter.1 ha).2⟩
    have w475049 := key i w153466 (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.le.trans (Finset.mem_filter.1 ha).2⟩
    have hg : gen i = (v394181 w585370)⁻¹ * v394181 w153466 := by rw [w009678]; group
    refine ⟨?_, w456038.2⟩
    rw [hg, map_mul, map_inv, w456038.1, w475049.1]
    group
  intro i
  obtain ⟨hg, hC⟩ := hgen i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hC, hg]
    group

end w439130.w705092.w823593.w994022
