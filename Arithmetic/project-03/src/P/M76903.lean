module
public import P.M03602

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w310290

namespace w868571

variable (w007888 : w868571)
include w007888

private lemma w445292 (n : ℕ) (p q : w310290) :
    (add p q).v324270 n = p.v324270 n + q.v324270 n := w007888.1 n p q

private lemma w144835 (n : ℕ) (p q : w310290) :
    (v121055 p q).v324270 n = p.v324270 n - q.v324270 n := w007888.2.1 n p q

private lemma w996143 (n : ℕ) (p q : w310290) :
    (mul p q).v324270 n = p.v324270 n * q.v324270 n := w007888.2.2.1 n p q

private lemma w457235 (n : ℕ) (p : w310290) (k : ℕ) :
    (pow p k).v324270 n = p.v324270 n ^ k := w007888.2.2.2.1 n p k

private lemma w117859 (n i : ℕ) (hi : i < n) : (v910903 i).v324270 n = X ⟨i, hi⟩ :=
  w007888.2.2.2.2.2.1 n i hi

private lemma w876529 (n i : ℕ) (hi : i < n) (p : w310290) :
    (w310290.v282541 i p).v324270 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.v324270 n) :=
  w007888.2.2.2.2.2.2.1 n i hi p

private lemma w713459 (n : ℕ) (lam : List ℤ) (p : w310290) (h : lam.length = n) :
    (w352812 n lam p).v324270 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.v324270 (n + 1)) :=
  w007888.2.2.2.2.2.2.2.1 n lam p h

private lemma w292094 (n : ℕ) (p : w310290) :
    (trunc n p).v324270 (n + 1) = rename Fin.castSucc (p.v324270 n) := w007888.2.2.2.2.2.2.2.2.1 n p

private lemma w400674 (n : ℕ) (l : List (w310290 × w310290)) :
    (w004896 l).v324270 n = (l.map fun x => x.1.v324270 n * x.2.v324270 n).sum :=
  w007888.2.2.2.2.2.2.2.2.2.1 n l

private lemma w821458 (n : ℕ) (p q : w310290) : w437927 n p q = true ↔ p.v324270 n = q.v324270 n :=
  w007888.2.2.2.2.2.2.2.2.2.2.1 n p q

private lemma w765294 (n : ℕ) (ok : ℕ → Bool) (p : w310290) (h : w045376 n ok p = true)
    (v : Fin n) (w573381 : v ∈ (p.v324270 n).vars) : ok v = true :=
  w007888.2.2.2.2.2.2.2.2.2.2.2.1 n ok p h v w573381

private lemma w321335 {K : Type} [CommRing K] {n : ℕ} (x : Fin n → K)
    (l : List (w310290 × w310290)) (h : ∀ p ∈ l, aeval x (p.2.v324270 n) = 0) :
    aeval x ((w004896 l).v324270 n) = 0 := by
  rw [w007888.w400674, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  simp [h p hp]

private lemma w870390 {K : Type} [CommRing K] {n : ℕ} {lam : List ℤ}
    (w605702 : lam.length = n) (x : Fin n → K) (p : w310290) :
    aeval x ((w352812 n lam p).v324270 n) =
      aeval (Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x) (p.v324270 (n + 1)) := by
  rw [w007888.w713459 n lam p w605702, ← AlgHom.comp_apply, comp_aeval]
  have hf : (fun i => aeval x (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X i)) =
      Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [map_sum]
    · simp
  rw [hf]

end w868571

namespace w374183

private structure w566053 (n : ℕ) (s : w374183) (ρ w436464 : List w310290) : Prop where
  w054206 : s.w192970.length = n
  w280313 : s.others.Nodup
  w734404 : ∀ x ∈ s.others, x < n
  degree_pos : 0 < s.degree
  w782847 : s.w686176.length = s.others.length
  w938877 : w045376 (n + 1) (s.w983068 n) s.leading = true
  w945104 : w045376 (n + 1) (fun i => s.w983068 n i || i == n) s.remainder = true
  remainder_lt : ∀ t ∈ s.remainder, t.1.getD n 0 < s.degree
  w362892 : w045376 (n + 1) (s.w983068 n) s.denominator = true
  w125818 :
    ∀ h ∈ s.w686176, w045376 (n + 1) (fun i => s.w983068 n i || i == n) h = true
  w977930 : w045376 (n + 1) (s.w983068 n) s.discriminant = true
  w096180 : w437927 (n + 1) (add (mul s.w096180.1 (s.w381559 n))
    (mul s.w096180.2 (w310290.v282541 n (s.w381559 n)))) s.discriminant = true
  w406474 : w437927 (n + 1) (mul s.leading s.w000383.1) s.delta = true
  w045210 : w437927 (n + 1) (mul s.denominator s.w000383.2.1) s.delta = true
  w040160 : w437927 (n + 1) (mul s.discriminant s.w000383.2.2.1) s.delta = true
  w204931 : w437927 (n + 1) (mul (mul (w310290.v282541 n (s.w381559 n))
    (pow s.denominator s.others.length)) s.w000383.2.2.2) s.delta = true
  w106650 : s.membership.length = ρ.length
  membership : ∀ x ∈ (ρ.map (trunc n)).zip s.membership, x.2.length = (s.equations n).length ∧
    w437927 (n + 1) (mul s.delta x.1) (w004896 (x.2.zip (s.equations n))) = true
  w226120 : s.cover.length = (s.equations n).length
  cover : ∀ x ∈ (s.equations n).zip s.cover, x.2.1.length = ρ.length ∧
    x.2.2.length = w436464.length ∧
    w437927 n (mul (pow (w352812 n s.w192970 s.delta) s.w192345)
      (pow (w352812 n s.w192970 x.1) s.w192345))
      (add (w004896 (x.2.1.zip ρ)) (w004896 (x.2.2.zip w436464))) = true

private lemma w110143 {n : ℕ} {s : w374183} {ρ w436464 : List w310290}
    (h : s.check n ρ w436464 = true) : s.w566053 n ρ w436464 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w911673⟩, h7⟩, w376869⟩, w004267⟩, w754179⟩, w206190⟩, h12⟩,
    h13⟩, w428469⟩, w147580⟩, w306891⟩, w299581⟩, w643135⟩, w164070⟩, w739633⟩ := h
  exact ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179, w206190, h12, h13, w428469, w147580, w306891, w299581, w643135, w164070,
    fun x hx => ⟨(w739633 x hx).1.1, (w739633 x hx).1.2, (w739633 x hx).2⟩⟩

variable (n : ℕ) (s : w374183)

private lemma w882682 (i : ℕ) : s.w983068 n i = false ↔ i = n ∨ i ∈ s.others := by
  by_cases h : i = n <;> simp [w983068, h]

private def w154943 : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => s.w983068 n i = false

private lemma w548738 (i : Fin (n + 1)) :
    i ∈ s.w154943 n ↔ (i : ℕ) = n ∨ (i : ℕ) ∈ s.others := by
  simp [w154943, w882682]

private lemma w787779 : Fin.last n ∈ s.w154943 n :=
  (w548738 n s _).2 (Or.inl (Fin.val_last n))

private def w744286 (i : ℕ) : w310290 :=
  if i = n then s.w381559 n
  else v121055 (mul s.denominator (v910903 i)) (s.w686176.getD (s.others.idxOf i) [])

variable {n s} {ρ w436464 : List w310290}

private lemma w870387 (hc : s.w566053 n ρ w436464) {i : ℕ} (hi : i ∈ s.others) :
    s.w686176.getD (s.others.idxOf i) [] ∈ s.w686176 := by
  have hk : s.others.idxOf i < s.w686176.length := by
    rw [hc.w782847]; exact List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable (w007888 : w868571)
include w007888

private lemma w140498 {p : w310290} (h : w045376 (n + 1) (s.w983068 n) p = true) :
    ∀ v ∈ (p.v324270 (n + 1)).vars, v ∉ s.w154943 n := by
  intro v w573381 hmem
  have := w007888.w765294 (n + 1) _ p h v w573381
  simp only [w154943, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem] at this
  exact Bool.false_ne_true this

private lemma w743277 {p : w310290}
    (h : w045376 (n + 1) (fun i => s.w983068 n i || i == n) p = true) :
    ∀ v ∈ (p.v324270 (n + 1)).vars, v ∉ s.w154943 n ∨ v = Fin.last n := by
  intro v w573381
  have := w007888.w765294 (n + 1) _ p h v w573381
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · left
    intro hmem
    simp only [w154943, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h'
    exact Bool.false_ne_true h'
  · exact Or.inr (Fin.ext h')

private lemma w835341 :
    (s.w381559 n).v324270 (n + 1) =
      s.leading.v324270 (n + 1) * X (Fin.last n) ^ s.degree + s.remainder.v324270 (n + 1) := by
  rw [w381559, w007888.w445292, w007888.w996143, w007888.w457235,
    w007888.w117859 (n + 1) n (Nat.lt_succ_self n)]
  rfl

private lemma w282747 (hc : s.w566053 n ρ w436464) :
    ∀ v ∈ ((s.w381559 n).v324270 (n + 1)).vars,
      v ∉ s.w154943 n ∨ v = Fin.last n := by
  intro v w573381
  rw [w835341 w007888] at w573381
  rcases Finset.mem_union.1 (vars_add_subset _ _ w573381) with h | h
  · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact Or.inl (w140498 w007888 hc.w938877 v h)
    · right
      have := vars_pow _ _ h
      rw [vars_X] at this
      exact Finset.mem_singleton.1 this
  · exact w743277 w007888 hc.w945104 v h

omit w007888 in
private lemma w558323 :
    (s.w744286 n (Fin.last n : ℕ)).v324270 (n + 1) =
      (s.w381559 n).v324270 (n + 1) := by
  rw [w744286]
  simp only [Fin.val_last, ↓reduceIte]

private lemma w632846 (i : Fin (n + 1)) (hi : (i : ℕ) ≠ n) :
    (s.w744286 n i).v324270 (n + 1) = s.denominator.v324270 (n + 1) * X i -
      (s.w686176.getD (s.others.idxOf (i : ℕ)) []).v324270 (n + 1) := by
  rw [w744286]
  simp only [hi, ↓reduceIte]
  rw [w007888.w144835, w007888.w996143, w007888.w117859 (n + 1) i i.isLt, Fin.eta]

private lemma w887242 (hc : s.w566053 n ρ w436464) (i : Fin (n + 1))
    (hi : i ∈ s.w154943 n) :
    ∀ v ∈ ((s.w744286 n i).v324270 (n + 1)).vars,
      v ∉ s.w154943 n ∨ v = Fin.last n ∨ v = i := by
  intro v w573381
  by_cases w660186 : (i : ℕ) = n
  · rw [w744286] at w573381
    simp only [w660186, ↓reduceIte] at w573381
    rcases w282747 w007888 hc v w573381 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hmem : (i : ℕ) ∈ s.others := ((w548738 n s i).1 hi).resolve_left w660186
    rw [w632846 w007888 i w660186] at w573381
    rcases Finset.mem_union.1 ((vars_sub_subset ..) w573381) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · exact Or.inl (w140498 w007888 hc.w362892 v h)
      · rw [vars_X] at h
        exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · rcases w743277 w007888
        (hc.w125818 _ (w870387 hc hmem)) v h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private lemma w849619 (hc : s.w566053 n ρ w436464) (i : Fin (n + 1))
    (hi : i ∈ s.w154943 n) (w660186 : (i : ℕ) ≠ n) :
    pderiv i ((s.w744286 n i).v324270 (n + 1)) = s.denominator.v324270 (n + 1) := by
  have hmem : (i : ℕ) ∈ s.others := ((w548738 n s i).1 hi).resolve_left w660186
  have w713276 : i ≠ Fin.last n := fun h => w660186 (by rw [h, Fin.val_last])
  rw [w632846 w007888 i w660186, map_sub, Derivation.leibniz, pderiv_X,
    pderiv_eq_zero_of_notMem_vars (fun h => w140498 w007888 hc.w362892
      i h hi),
    pderiv_eq_zero_of_notMem_vars (fun h => (w743277 w007888
      (hc.w125818 _ (w870387 hc hmem)) i h).elim (· hi) w713276)]
  simp

omit w007888 in
private lemma w249354 :
    (s.w154943 n).card ≤ s.others.length + 1 := by
  calc (s.w154943 n).card ≤ (n :: s.others).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (Fin.val_injective.injOn)
        rcases (w548738 n s i).1 hi with h | h <;> simp [h]
    _ ≤ (n :: s.others).length := List.toFinset_card_le _
    _ = s.others.length + 1 := rfl

private lemma w004309 (hc : s.w566053 n ρ w436464) :
    (Matrix.of fun i j : s.w154943 n =>
      pderiv (j : Fin (n + 1)) ((s.w744286 n (i : Fin (n + 1))).v324270 (n + 1))).det ∣
      s.delta.v324270 (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · let a : s.w154943 n := ⟨Fin.last n, w787779 n s⟩
    rw [Fintype.prod_eq_mul_prod_compl a]
    have hdiag : ∀ i ∈ ({a}ᶜ : Finset (s.w154943 n)),
        Matrix.of (fun i j : s.w154943 n =>
          pderiv (j : Fin (n + 1)) ((s.w744286 n (i : Fin (n + 1))).v324270 (n + 1))) i i =
          s.denominator.v324270 (n + 1) := by
      intro i hi
      have hia : i ≠ a := by simpa using hi
      have w660186 : ((i : Fin (n + 1)) : ℕ) ≠ n := fun h => hia (Subtype.ext (Fin.ext h))
      exact w849619 w007888 hc i i.2 w660186
    rw [Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
    have w159613 := (w007888.w821458 _ _ _).1 hc.w204931
    rw [w007888.w996143, w007888.w996143, w007888.w457235,
      w007888.w876529 (n + 1) n (Nat.lt_succ_self n)] at w159613
    have hG : Matrix.of (fun i j : s.w154943 n =>
        pderiv (j : Fin (n + 1)) ((s.w744286 n (i : Fin (n + 1))).v324270 (n + 1))) a a =
        pderiv (Fin.last n) ((s.w381559 n).v324270 (n + 1)) := by
      simp only [Matrix.of_apply, a]
      rw [w558323]
    rw [hG]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ ?_)) (Dvd.intro _ w159613)
    have := w249354 (n := n) (s := s)
    omega
  · intro i j hji
    simp only [Matrix.of_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro hj
    have w699282 : (j : Fin (n + 1)) < i := hji
    rcases w887242 w007888 hc i i.2 j hj with h | h | h
    · exact h j.2
    · exact absurd (h ▸ w699282.trans_le (Fin.le_last _)) (lt_irrefl _)
    · exact absurd (h ▸ w699282) (lt_irrefl _)

private def v863302 (hc : s.w566053 n ρ w436464) : v897773 (Fin (n + 1)) where
  dependent := s.w154943 n
  eqn i := (s.w744286 n (i : Fin (n + 1))).v324270 (n + 1)
  Δ := s.delta.v324270 (n + 1)
  w245440 := w004309 w007888 hc

private lemma w918596 {p q : w310290} (h : w437927 (n + 1) (mul p q) s.delta = true) :
    p.v324270 (n + 1) ∣ s.delta.v324270 (n + 1) := by
  rw [w007888.w821458, w007888.w996143] at h
  exact Dvd.intro _ h

private lemma w407719 (hc : s.w566053 n ρ w436464) :
    (v863302 w007888 hc).Δ = s.delta.v324270 (n + 1) := rfl

private lemma w944733 (hc : s.w566053 n ρ w436464)
    (i : (v863302 w007888 hc).dependent) :
    (v863302 w007888 hc).eqn i = (s.w744286 n (i : Fin (n + 1))).v324270 (n + 1) := rfl

private def w596944 (hc : s.w566053 n ρ w436464) :
    (v863302 w007888 hc).w233085 where
  w719260 := Fin.last n
  w030057 := w787779 n s
  degree := s.degree
  degree_pos := hc.degree_pos
  leading := s.leading.v324270 (n + 1)
  remainder := s.remainder.v324270 (n + 1)
  w108578 := by
    change (s.w744286 n (Fin.last n : ℕ)).v324270 (n + 1) = _
    rw [w558323, w835341 w007888]
  w768566 := w007888.2.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1) (Fin.last n) s.degree s.remainder
    hc.degree_pos
    (by simpa using hc.remainder_lt)
  w271371 := by
    change ∀ v ∈ ((s.w744286 n (Fin.last n : ℕ)).v324270 (n + 1)).vars, _
    rw [w558323]
    exact w282747 w007888 hc
  w035393 := w140498 w007888 hc.w938877
  denominator := s.denominator.v324270 (n + 1)
  w131410 := w140498 w007888 hc.w362892
  w374670 x := (s.w686176.getD (s.others.idxOf (x : ℕ)) []).v324270 (n + 1)
  w674642 x hx w713276 := w743277 w007888 (hc.w125818 _
    (w870387 hc (((w548738 n s x).1 hx).resolve_left
      fun h => w713276 (Fin.ext (by rw [h, Fin.val_last])))))
  w534404 x hx := w632846 w007888 x.1
    fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
  discriminant := s.discriminant.v324270 (n + 1)
  w066564 := w140498 w007888 hc.w977930
  w435420 := s.w096180.1.v324270 (n + 1)
  w525668 := s.w096180.2.v324270 (n + 1)
  w096180 := by
    have h := (w007888.w821458 _ _ _).1 hc.w096180
    rw [w007888.w445292, w007888.w996143, w007888.w996143,
      w007888.w876529 (n + 1) n (Nat.lt_succ_self n)] at h
    change _ * (s.w744286 n (Fin.last n : ℕ)).v324270 (n + 1) +
      _ * pderiv (Fin.last n) ((s.w744286 n (Fin.last n : ℕ)).v324270 (n + 1)) = _
    rw [w558323]
    exact h
  w555777 := w918596 w007888 hc.w406474
  w856439 := w918596 w007888 hc.w045210
  w411171 := w918596 w007888 hc.w040160

omit w007888 in
private lemma w405216 (hc : s.w566053 n ρ w436464) (i : Fin (n + 1))
    (hi : i ∈ s.w154943 n) : s.w744286 n i ∈ s.equations n := by
  by_cases w660186 : (i : ℕ) = n
  · rw [w744286]
    simp only [w660186, ↓reduceIte]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hmem : (i : ℕ) ∈ s.others := ((w548738 n s i).1 hi).resolve_left w660186
    have hk : s.others.idxOf (i : ℕ) < s.others.length := List.idxOf_lt_length_of_mem hmem
    have hk' : s.others.idxOf (i : ℕ) < s.w686176.length := hc.w782847 ▸ hk
    have hz : s.others.idxOf (i : ℕ) < (s.others.zip s.w686176).length := by
      rw [List.length_zip]; omega
    rw [w744286]
    simp only [w660186, ↓reduceIte]
    refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨_, List.getElem_mem hz, ?_⟩))
    rw [List.getElem_zip]
    simp only [List.getElem_idxOf hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

omit w007888 in
private lemma w486894 (hc : s.w566053 n ρ w436464) {e : w310290}
    (he : e ∈ s.equations n) : ∃ i ∈ s.w154943 n, s.w744286 n i = e := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Fin.last n, w787779 n s, ?_⟩
    rw [w744286]
    simp only [Fin.val_last, ↓reduceIte]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have w578897 : k < s.others.length := by rw [List.length_zip] at hk; omega
    have w053627 : k < s.w686176.length := by rw [List.length_zip] at hk; omega
    have hlt : s.others[k] < n := hc.w734404 _ (List.getElem_mem w578897)
    refine ⟨⟨s.others[k], by omega⟩,
      (w548738 n s _).2 (Or.inr (List.getElem_mem w578897)), ?_⟩
    rw [w744286]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, List.getElem_zip,
      hc.w280313.idxOf_getElem k w578897]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem w053627, Option.getD_some]

private lemma w715513 (hc : s.w566053 n ρ w436464) (j : Fin ρ.length) :
    (v863302 w007888 hc).Δ * rename Fin.castSucc ((ρ.get j).v324270 n) ∈
      Ideal.span (Set.range (v863302 w007888 hc).eqn) := by
  have hj : (j : ℕ) < ((ρ.map (trunc n)).zip s.membership).length := by
    simp [hc.w106650]
  obtain ⟨-, h⟩ := hc.membership _ (List.getElem_mem hj)
  rw [w007888.w821458] at h
  simp only [List.getElem_zip, List.getElem_map, w007888.w996143, w007888.w292094,
    w007888.w400674] at h
  change s.delta.v324270 (n + 1) * _ ∈ _
  rw [List.get_eq_getElem, h]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, w278394⟩ := w486894 hc (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩)
  change (s.w744286 n i).v324270 (n + 1) = _
  rw [w278394]

private lemma w344329 (hc : s.w566053 n ρ w436464) {b : ℕ} (hb : s.size n ≤ b) :
    (v863302 w007888 hc).w016848 b := by
  have hp : ∀ p ∈ s.delta :: s.equations n,
      (p.v324270 (n + 1)).totalDegree ≤ b ∧ ∀ a, |(p.v324270 (n + 1)).coeff a| ≤ b := by
    intro p hp
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := w310290.size (n + 1)) hp)
    have h2 : ((s.delta :: s.equations n).map (w310290.size (n + 1))).sum ≤ b := by
      unfold w374183.size at hb; omega
    obtain ⟨hd, w639332⟩ := w007888.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1) p
    refine ⟨by omega, fun a => (w639332 a).trans ?_⟩
    exact_mod_cast h1.trans h2
  refine ⟨?_, fun i => hp _ (List.mem_cons_of_mem _ (w405216 hc i i.2)),
    hp _ (List.mem_cons.2 (Or.inl rfl))⟩
  rw [Fintype.card_fin]
  unfold w374183.size at hb
  omega

omit w007888 in
private lemma w256856 {b : ℕ} (hb : s.size n ≤ b) (l : ℕ) :
    |s.w192970.getD l 0| ≤ b := by
  have h : (s.w192970.getD l 0).natAbs ≤ (s.w192970.map Int.natAbs).sum := by
    by_cases hl : l < s.w192970.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  unfold w374183.size at hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show (s.w192970.getD l 0).natAbs ≤ b by omega)

end w374183

theorem w781074 : w426269 := by
  classical
  intro w007888 n ρ c w512059
  simp only [w683990, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at w512059
  obtain ⟨⟨⟨⟨hN, -⟩, -⟩, w759487⟩, w264725⟩ := w512059
  have hc : ∀ t : Fin c.1.length,
      (c.1.get t).w566053 n ρ ((c.1.map (w374183.w478615 n)).take t) := by
    intro t
    have h := w264725 t t.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some] at h
    exact w374183.w110143 h
  have hsize : ∀ t : Fin c.1.length, (c.1.get t).size n ≤ w642404 n c := by
    intro t
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := w374183.size n) (List.get_mem c.1 t))
    unfold w642404
    omega
  refine ⟨fun t => w374183.v863302 w007888 (hc t),
    fun t l => (c.1.get t).w192970.getD l 0, fun t => ⟨⟨w374183.w596944 w007888 (hc t)⟩,
      w374183.w344329 w007888 (hc t) (hsize t),
      fun l => w374183.w256856 (hsize t) l⟩,
    fun t j => w374183.w715513 w007888 (hc t) j, ?_⟩
  intro K _ _ x hx
  have hρ : ∀ r ∈ ρ, aeval x (r.v324270 n) = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact hx j
  have hex : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].w478615 n).v324270 n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (aeval x) ((w007888.w821458 _ _ _).1 w759487)
    rw [w007888.w445292, map_add,
      w007888.w321335 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
      w007888.w321335 x _ ?_, w007888.2.2.2.2.1, aeval_C, add_zero] at h
    · have h' := h.symm
      rw [eq_intCast, Int.cast_eq_zero] at h'
      exact hN h'
    · intro p hp
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 (List.of_mem_zip (a := p.1) hp).2
      rw [← hkp, List.getElem_map]
      exact hno k (by simpa using hk)
  obtain ⟨t, ht, w713276, w159613⟩ : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].w478615 n).v324270 n) ≠ 0 ∧
        ∀ k < t, ∀ hk : k < c.1.length, aeval x ((c.1[k].w478615 n).v324270 n) = 0 := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hk' => ?_⟩
    by_contra h
    exact Nat.find_min hex hk ⟨hk', h⟩
  have hct := hc ⟨t, ht⟩
  have hne' : aeval x ((w352812 n (c.1.get ⟨t, ht⟩).w192970
      (c.1.get ⟨t, ht⟩).delta).v324270 n) ≠ 0 := by
    rw [List.get_eq_getElem]
    exact w713276
  have w605702 := hct.w054206
  have w964022 : ∀ e ∈ (c.1.map (w374183.w478615 n)).take t,
      aeval x (e.v324270 n) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take, List.getElem_map]
    simp only [List.length_take, List.length_map] at hk
    exact w159613 k (by omega) (by omega)
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · beta_reduce
    have heq : ∀ e ∈ (c.1.get ⟨t, ht⟩).equations n,
        aeval (Fin.lastCases
          (∑ l : Fin n, ((c.1.get ⟨t, ht⟩).w192970.getD (l : ℕ) 0 : K) * x l) x)
          (e.v324270 (n + 1)) = 0 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      have hz : k < (((c.1.get ⟨t, ht⟩).equations n).zip (c.1.get ⟨t, ht⟩).cover).length := by
        rw [List.length_zip, hct.w226120]; omega
      obtain ⟨-, -, h⟩ := hct.cover _ (List.getElem_mem hz)
      have h' := congrArg (aeval x) ((w007888.w821458 _ _ _).1 h)
      rw [w007888.w996143, w007888.w457235, w007888.w457235, w007888.w445292, map_mul, map_pow,
        map_pow, map_add,
        w007888.w321335 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
        w007888.w321335 x _ (fun p hp => w964022 _ (List.of_mem_zip (a := p.1) hp).2),
        add_zero, ← mul_pow] at h'
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h') with h'' | h''
      · exact absurd h'' hne'
      · rw [w007888.w870390 w605702, List.getElem_zip] at h''
        exact h''
    intro i
    rw [w374183.w944733]
    exact heq _ (w374183.w405216 hct i i.2)
  · beta_reduce
    rw [w374183.w407719, ← w007888.w870390 w605702]
    exact hne'

end w439130.w611278
