module
public import P.M77255

@[expose] public section

noncomputable section
namespace w387988.w233111
open MvPolynomial w439130.V w439130.V.w618655

private theorem w900793 {α β : Type} {g : ℕ} {f : α → β} (hf : Function.Injective f)
    {P : MvPolynomial α ℤ} (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem w462714 {α β : Type} {f : α → β} {l : β} (hl : l ∉ Set.range f)
    (P : MvPolynomial α ℤ) : pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    have ha : f a ≠ l := fun h => hl ⟨a, h⟩
    classical
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_zero, add_zero]
    rw [pderiv_X, Pi.single_eq_of_ne ha, smul_zero]

private theorem w859042 {α β F : Type} [Fintype α] [Fintype β] [Field F] {f : α → β}
    (hf : Function.Injective f) (x V : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, V l * aeval x (pderiv l (rename f P)) = ∑ a, V (f a) * aeval (x ∘ f) (pderiv a P) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) fun a => ?_).symm
  · rw [w462714 hl, map_zero, mul_zero]
  · rw [pderiv_rename hf, aeval_rename]

private theorem w288766 {n F : Type} [Fintype n] [DecidableEq n] [Field F]
    {M : Matrix n n F} (h : M.det ≠ 0) (b : n → F) : ∃ y, M.mulVec y = b :=
  Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)) b

private theorem w554888 {Z F : Type} [Fintype Z] [DecidableEq Z] [Field F] {U : Finset Z}
    {H : Z → MvPolynomial Z ℤ} {z : Z → F} (h : w991101 U H z) :
    (Matrix.of fun j k : {j // j ∉ U} => aeval z (pderiv k.1 (H j.1))).det ≠ 0 := by
  intro w557112
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 w557112
  let v : Z → F := fun l => if hl : l ∈ U then 0 else w ⟨l, hl⟩
  have w573381 : v = 0 := h.2 v (fun l hl => by simp [v, hl]) fun i hi => by
    have hn : ∀ x : {x // x ∉ U}, (x.1 ∈ U) = False := fun x => eq_false x.2
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
    simp [v, hn]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw ⟨i, hi⟩
  exact hw0 (funext fun k => by simpa [v, k.2] using congrFun w573381 k.1)

private theorem w105502 {Z F : Type} [Fintype Z] [DecidableEq Z] [Field F] {U : Finset Z}
    {H : Z → MvPolynomial Z ℤ} {z : Z → F} (h : w991101 U H z) {u : Z} (hu : u ∈ U) :
    ∃ c : Z → F, (∀ l ∈ U, c l = if l = u then 1 else 0) ∧
      ∀ j ∉ U, ∑ l, c l * aeval z (pderiv l (H j)) = 0 := by
  obtain ⟨w, hw⟩ := w288766 (w554888 h)
    fun j => -aeval z (pderiv u (H j.1))
  refine ⟨fun l => if hl : l ∈ U then (if l = u then 1 else 0) else w ⟨l, hl⟩, fun l hl => by simp [hl],
    fun j hj => ?_⟩
  have hn : ∀ x : {x // x ∉ U}, (x.1 ∈ U) = False := fun x => eq_false x.2
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  have hp : ∀ x : {x // x ∈ U}, (x.1 ∈ U) = True := fun x => eq_true x.2
  simp only [hn, hp, dite_true, dite_false, Subtype.coe_eta]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun b _ hb => by
    simp [show b.1 ≠ u from fun e => hb (Subtype.ext e)]) (by simp)]
  have := congrFun hw ⟨j, hj⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
  have hw' : ∑ i, w i * aeval z (pderiv i.1 (H j)) = -aeval z (pderiv u (H j)) := by
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [↓reduceIte, one_mul]
  linear_combination hw'

private theorem w007023 {ι α F : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [CommRing F] (M : Matrix (ι × α) (ι × α) F) (h : ∀ i i' a a', i ≠ i' → M (i, a) (i', a') = 0) :
    M.det = ∏ i, (Matrix.of fun a a' => M (i, a) (i, a')).det := by
  have hM : M = (Matrix.blockDiagonal fun i => Matrix.of fun a a' => M (i, a) (i, a')).submatrix
      (Equiv.prodComm ι α) (Equiv.prodComm ι α) := by
    ext ⟨i, a⟩ ⟨i', a'⟩
    by_cases hi : i = i'
    · subst hi; simp [Matrix.blockDiagonal_apply_eq]
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ hi, h _ _ _ _ hi]
  conv_lhs => rw [hM]
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

theorem w191799 : w343511 := by
  intro g r Z σ ν F _ _ _ _ _ _ _ ρ U H z x v hρ hH hE hV
  choose c hcU w702812 using fun u : U => w105502 hE u.2
  have hy : ∀ (u : U) (i : Fin r), ∃ y : ν → F, ∀ n, ∑ m, y m * aeval (Sum.elim z (x i))
      (pderiv (.inr (.inr m)) (ρ n)) = -∑ l, c u l * aeval (Sum.elim z (x i)) (pderiv (.inl l) (ρ n)) := by
    intro u i
    obtain ⟨y, hy⟩ := w288766 (hV i).2.1
      fun n => -∑ l, c u l * aeval (Sum.elim z (x i)) (pderiv (.inl l) (ρ n))
    refine ⟨y, fun n => ?_⟩
    rw [← congrFun hy n]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  choose y hy using hy
  let eZ : Z → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun j =>
    if h : j ∈ U then .inl (.inl ⟨j, h⟩) else .inr (.inl ⟨j, h⟩)
  let w164545 : Fin r → σ ⊕ ν → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun i =>
    Sum.elim (fun s => .inl (.inr (i, s))) fun n => .inr (.inr (i, n))
  let w188036 : Fin r → Z ⊕ σ ⊕ ν → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun i => Sum.elim eZ (w164545 i)
  have w112515 : Function.Injective eZ := by
    intro a b hab
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [eZ, ha, hb] at hab <;> exact hab
  have heC : ∀ i, Function.Injective (w164545 i) := by
    intro i a b hab
    cases a <;> cases b <;> simp_all [w164545]
  have w930525 : ∀ i a b, eZ a ≠ w164545 i b := by
    intro i a b
    by_cases ha : a ∈ U <;> cases b <;> simp [eZ, w164545, ha]
  have w971338 : ∀ i, Function.Injective (w188036 i) := by
    intro i a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg _ (w112515 hab)
    · exact absurd hab (w930525 i a b)
    · exact absurd hab.symm (w930525 i b a)
    · exact congrArg _ (heC i hab)
  let R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ :=
    Sum.elim (fun j => rename eZ (H j.1)) fun p => rename (w188036 p.1) (ρ p.2)
  let V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F := Sum.elim
    (fun u => Sum.elim (Sum.elim (fun u' => c u u'.1) 0) (Sum.elim (fun k => c u k.1) fun p => y u p.1 p.2))
    fun q => Sum.elim (Sum.elim 0 fun p => if p.1 = q.1 then v q.1 q.2 (.inl p.2) else 0)
      (Sum.elim 0 fun p => if p.1 = q.1 then v q.1 q.2 (.inr p.2) else 0)
  refine ⟨R, V, ?_, ?_⟩
  · rintro (j | p)
    · exact w900793 w112515 (hH _)
    · exact w900793 (w971338 _) (hρ _)
  intro X
  have hXZ : X ∘ eZ = z := by
    funext j
    by_cases h : j ∈ U
    · simp only [Function.comp_apply, eZ, h, dite_true]; rfl
    · simp only [Function.comp_apply, eZ, h, dite_false]; rfl
  have hXC : ∀ i a, X (w164545 i a) = x i a := by intro i a; cases a <;> rfl
  have w940141 : ∀ i, X ∘ w188036 i = Sum.elim z (x i) := by
    intro i; funext a
    rcases a with a | a
    · exact congrFun hXZ a
    · exact hXC i a
  have w808592 : ∀ u l, V (.inl u) (eZ l) = c u l := by
    intro u l
    by_cases h : l ∈ U
    · simp only [eZ, h, dite_true]; rfl
    · simp only [eZ, h, dite_false]; rfl
  have w969059 : ∀ q l, V (.inr q) (eZ l) = 0 := by
    intro q l
    by_cases h : l ∈ U
    · simp only [eZ, h, dite_true]; rfl
    · simp only [eZ, h, dite_false]; rfl
  have w253732 : ∀ q i a, V (.inr q) (w164545 i a) = if i = q.1 then v q.1 q.2 a else 0 := by
    intro q i a; cases a <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun I => ?_⟩
  ·
    rintro (j | p)
    · show aeval X (rename eZ (H j.1)) = 0
      rw [aeval_rename, hXZ]; exact hE.1 j.1 j.2
    · show aeval X (rename (w188036 p.1) (ρ p.2)) = 0
      rw [aeval_rename, w940141]; exact (hV p.1).1 p.2
  ·
    set M := Matrix.of fun (i j : {j // j ∉ U} ⊕ Fin r × ν) => aeval X (pderiv (.inr j) (R i)) with hM
    have h12 : M.toBlocks₁₂ = 0 := by
      ext j p
      show aeval X (pderiv (.inr (.inr p)) (rename eZ (H j.1))) = 0
      rw [w462714, map_zero]
      rintro ⟨l, hl⟩
      by_cases h : l ∈ U <;> simp [eZ, h] at hl
    rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂]
    refine mul_ne_zero ?_ ?_
    · convert w554888 hE using 2
      ext j k
      show aeval X (pderiv (.inr (.inl k)) (rename eZ (H j.1))) = _
      rw [show (Sum.inr (Sum.inl k) : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) = eZ k.1 by
        simp [eZ, k.2], pderiv_rename w112515, aeval_rename, hXZ]
      rfl
    · rw [w007023]
      · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        convert (hV i).2.1 using 2
        ext n m
        show aeval X (pderiv (w188036 i (.inr (.inr m))) (rename (w188036 i) (ρ n))) = _
        rw [pderiv_rename (w971338 i), aeval_rename, w940141]
        rfl
      · intro i i' n m hii'
        show aeval X (pderiv (.inr (.inr (i', m))) (rename (w188036 i) (ρ n))) = 0
        rw [w462714, map_zero]
        rintro ⟨a, ha⟩
        rcases a with a | a | a
        · by_cases h : a ∈ U <;> simp [w188036, eZ, h] at ha
        · simp [w188036, w164545] at ha
        · simp [w188036, w164545] at ha; exact hii' ha.1
  ·
    rintro (u | ⟨i, s⟩) (u' | ⟨i', s'⟩)
    · show c u u'.1 = _
      rw [hcU u u'.1 u'.2]
      by_cases h : u = u'
      · subst h; simp
      · simp [h, show u'.1 ≠ u.1 from fun e => h (Subtype.ext e.symm)]
    · simp [V]
    · simp [V]
    · show (if i' = i then v i s (.inl s') else 0) = _
      by_cases h : i' = i
      · subst h; simp [(hV i').2.2.1]
      · simp [h, Ne.symm h]
  ·
    rintro (u | ⟨i', s⟩) (j | ⟨i, n⟩)
    · show ∑ l, V (.inl u) l * aeval X (pderiv l (rename eZ (H j.1))) = 0
      rw [w859042 w112515, hXZ]
      simp only [w808592]
      exact w702812 u j.1 j.2
    · show ∑ l, V (.inl u) l * aeval X (pderiv l (rename (w188036 i) (ρ n))) = 0
      rw [w859042 (w971338 _), w940141, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∀ l, V (.inl u) (w188036 i (.inl l)) = c u l := w808592 u
      have h2 : ∀ s, V (.inl u) (w188036 i (.inr (.inl s))) = 0 := fun _ => rfl
      have h3 : ∀ m, V (.inl u) (w188036 i (.inr (.inr m))) = y u i m := fun _ => rfl
      simp only [h1, h2, h3, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hy u i n, add_neg_cancel]
    · show ∑ l, V (.inr (i', s)) l * aeval X (pderiv l (rename eZ (H j.1))) = 0
      rw [w859042 w112515]
      simp [w969059]
    · show ∑ l, V (.inr (i', s)) l * aeval X (pderiv l (rename (w188036 i) (ρ n))) = 0
      rw [w859042 (w971338 _), w940141, Fintype.sum_sum_type]
      have h1 : ∀ l, V (.inr (i', s)) (w188036 i (.inl l)) = 0 := w969059 _
      have h2 : ∀ b, V (.inr (i', s)) (w188036 i (.inr b)) = if i = i' then v i' s b else 0 := w253732 _ i
      simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
      by_cases h : i = i'
      · subst h; simpa only [↓reduceIte] using (hV i).2.2.2 s n
      · simp [h]
  ·
    have key : ∀ M : Matrix (U ⊕ Fin r × σ) (U ⊕ Fin r × σ) F, M.toBlocks₂₁ = 0 →
        M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := fun M h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h]
      rw [Matrix.det_fromBlocks_zero₂₁]
    simp only [w015344]
    rw [key _ ?_]
    · congr 1
      · trans (Matrix.diagonal fun u : U => (z u.1)⁻¹).det
        · congr 1
          ext u u'
          show c u u'.1 / z u'.1 = _
          rw [hcU u u'.1 u'.2, Matrix.diagonal_apply]
          by_cases h : u = u'
          · subst h; simp
          · simp [h, show u'.1 ≠ u.1 from fun e => h (Subtype.ext e.symm)]
        · rw [Matrix.det_diagonal]
      · rw [w007023]
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          ext s s'
          show V (.inr (i, s)) (w164545 i (I i s')) / X (w164545 i (I i s')) = v i s (I i s') / x i (I i s')
          rw [w253732, hXC]; simp
        · intro i i' s s' h
          show V (.inr (i, s)) (w164545 i' (I i' s')) / X (w164545 i' (I i' s')) = 0
          rw [w253732]; simp [Ne.symm h]
    · ext q u
      show V (.inr q) (.inl (.inl u)) / X (.inl (.inl u)) = 0
      simp [V]

end w387988.w233111
