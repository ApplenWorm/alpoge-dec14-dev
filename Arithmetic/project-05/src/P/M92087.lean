module

public import P.M10828

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open MvPolynomial Encodable w439130.V.w618655 w439130.V.w052580.w971130

private lemma w196662 (hL : w173926) {a n E : ℕ} {K : Type} [Field K] [CharZero K]
    (x' : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, x' i = y i) (C : w659906)
    (hC : C.v022429 a (a + n) = true) (w005232 : ∀ q ∈ C.w910599, v107705.val x' q = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x' i) = ⊤) (hE : encode C ≤ E) :
    ∃ A : w624375 y n, A.s ≤ E ∧ (∀ i, ∃ t ∈ C.w083519, A.x i = x' t) ∧
      (∀ i, v992012 E (A.ρ i)) ∧ v992012 (w184559 E) A.inv := by
  classical
  obtain ⟨U, V, R, w056596, T⟩ := C
  have w800729 := hC
  simp only [w659906.v022429, w659906.w083519, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.elem_eq_mem] at w800729
  obtain ⟨⟨⟨⟨⟨⟨⟨hU, hR⟩, w144644⟩, hT⟩, w480907⟩, w286941⟩, w882949⟩, w137398⟩ := w800729
  have w371901 : U.length = n := by omega
  have hnd : (U ++ V).Nodup := List.nodup_iff_count_eq_one.2 fun t ht => (w480907 t ht).2
  let ind : Fin n ⊕ Fin V.length → ℕ := Sum.elim (fun p => (p : ℕ)) (fun q => n + q)
  let e : Fin a ⊕ Fin n ⊕ Fin V.length → ℕ :=
    Sum.elim (fun i => (i : ℕ)) (fun t => (U ++ V).getD (ind t) 0)
  have hind : ∀ t, ind t < (U ++ V).length := by
    rintro (p | q)
    · simp only [ind, Sum.elim_inl, List.length_append]; have := p.isLt; omega
    · simp only [ind, Sum.elim_inr, List.length_append]; have := q.isLt; omega
  have hgen : ∀ t, e (.inr t) ∈ U ++ V := fun t => by
    simp only [e, Sum.elim_inr]
    rw [List.getD_eq_getElem _ _ (hind t)]
    exact List.getElem_mem _
  have he : Function.Injective e := by
    rintro (i | t) (i' | t') h
    · simp only [e, Sum.elim_inl] at h
      exact congrArg _ (Fin.ext h)
    · exfalso
      have h1 := (w480907 _ (hgen t')).1
      rw [← h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i.isLt
      omega
    · exfalso
      have h1 := (w480907 _ (hgen t)).1
      rw [h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i'.isLt
      omega
    · simp only [e, Sum.elim_inr] at h
      rw [List.getD_eq_getElem _ _ (hind t), List.getD_eq_getElem _ _ (hind t')] at h
      have h2 := (hnd.getElem_inj_iff).1 h
      congr 1
      rcases t with p | q <;> rcases t' with p' | q' <;>
        simp only [ind, Sum.elim_inl, Sum.elim_inr] at h2
      · exact congrArg _ (Fin.ext h2)
      · have := p.isLt; omega
      · have := p'.isLt; omega
      · exact congrArg _ (Fin.ext (by omega))
  have w840286 : ∀ j, j < a ∨ j ∈ U ++ V → ∃ t, e t = j := by
    rintro j (hj | hj)
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      rcases lt_or_ge k n with w999132 | w999132
      · exact ⟨.inr (.inl ⟨k, w999132⟩), by simp [e, ind, List.getElem?_eq_getElem hk]⟩
      · have hk' : k - n < V.length := by
          simp only [List.length_append] at hk; omega
        exact ⟨.inr (.inr ⟨k - n, hk'⟩), by
          simp [e, ind, show n + (k - n) = k by omega, List.getElem?_eq_getElem hk]⟩
  have w195095 : ∀ p : v107705, p.w692196 a (U ++ V) = true → ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i :=
    fun p hp m hm i hi => w840286 i (w540676.1 hp m hm i hi)
  let xC : Fin n ⊕ Fin V.length → K := fun t => x' (e (.inr t))
  have hz : Sum.elim y xC = fun t => x' (e t) := by
    funext t
    rcases t with i | t
    · simp [e, hy]
    · rfl
  have w601425 : encode V ≤ E :=
    (w656387 (V, R, w056596, T)).trans ((w470958 (U, V, R, w056596, T)).trans hE)
  have hRE : encode R ≤ E := (w656387 (R, w056596, T)).trans ((w470958 (V, R, w056596, T)).trans
    ((w470958 (U, V, R, w056596, T)).trans hE))
  have w652300 : encode w056596 ≤ E := (w656387 (w056596, T)).trans ((w470958 (R, w056596, T)).trans
    ((w470958 (V, R, w056596, T)).trans ((w470958 (U, V, R, w056596, T)).trans hE)))
  have w465604 : ∀ r : Fin V.length, R.getD r [] ∈ R := fun r => by
    rw [List.getD_eq_getElem _ _ (by have := r.isLt; omega)]
    exact List.getElem_mem _
  have hM : ∀ c l : ℕ, ((w056596.getD c []).getD l []).w692196 a (U ++ V) = true ∧
      encode ((w056596.getD c []).getD l []) ≤ E := by
    intro c l
    rcases w238740 w056596 [] c with hc | hc
    · rcases w238740 (w056596.getD c []) [] l with hl | hl
      · exact ⟨w882949 _ hc _ hl, (w149721 hl).trans ((w149721 hc).trans w652300)⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · rw [hc, List.getD_nil]; exact ⟨rfl, by simp⟩
  let ρ : Fin V.length → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ := fun r =>
    v107705.val (w689681 e) (R.getD r [])
  let w271790 : Matrix (Fin V.length) (Fin V.length) (MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ) :=
    Matrix.of fun l c => v107705.val (w689681 e) ((w056596.getD c []).getD l [])
  have w197245 : ∀ (k : Fin a ⊕ Fin n ⊕ Fin V.length) (p : v107705), p.w692196 a (U ++ V) = true →
      aeval (fun t => x' (e t)) (pderiv k (v107705.val (w689681 e) p)) =
        v107705.val x' (p.v187407 (e k)) := by
    intro k p hp
    rw [show (fun t => x' (e t)) = x' ∘ e from rfl, ← aeval_rename, ← pderiv_rename he,
      w182704 e p (w195095 p hp), w572598 hL]
  have hVl : ∀ l : Fin V.length, (U ++ V).getD (n + l) 0 = V.getD l 0 := fun l => by
    simp [List.getD_eq_getElem?_getD, w371901]
  have w112325 : (Matrix.of fun r l : Fin V.length =>
        v107705.val x' ((R.getD r []).v187407 ((U ++ V).getD (n + l) 0))) *
      (Matrix.of fun l c : Fin V.length => v107705.val x' ((w056596.getD c []).getD l [])) = 1 := by
    ext r c
    have hr : (r : ℕ) < R.length := by have := r.isLt; omega
    have hc : (c : ℕ) < w056596.length := by have := c.isLt; omega
    have hm : (v107705.v580090 (V.map fun l => R[r].v187407 l) w056596[c]).v121055
        (if (r : ℕ) = c then [(false, [])] else []) ∈ w659906.w910599 (U, V, R, w056596, T) := by
      simp only [w659906.w910599, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨(R[r], r), w287497 hr, (w056596[c], c), w287497 hc, rfl⟩)
    have h := w005232 _ hm
    rw [v701206 hL, sub_eq_zero, w954576 hL, List.length_map, ← Fin.sum_univ_eq_sum_range] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : v107705.val x' (if (r : ℕ) = c then [(false, [])] else []) = if r = c then 1 else 0 := by
      by_cases hrc : r = c
      · subst hrc; simp [v107705.val]
      · have w138051 : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
        simp [hrc, w138051, w613001]
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < V.length := l.isLt
    simp only [Matrix.of_apply]
    have hl' : (l : ℕ) < (V.map fun l => R[r].v187407 l).length := by simp
    simp only [hVl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hl', List.getElem_map]
    rfl
  refine ⟨(⟨V.length, xC, ρ, w271790.det, ?_, ?_, ?_, ?_⟩ : w624375 y n),
    (length_le_encode V).trans w601425, fun i => ⟨_, hgen i, rfl⟩,
    fun r => w574471 e ((w149721 (w465604 r)).trans hRE), ?_⟩
  · intro t h0
    have := w433479 (U, V, R, w056596, T) w005232 (hgen t)
    simp only [xC] at h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro r
    rw [hz]
    exact (w485287 e _ (w195095 _ (w286941 _ (w465604 r))) x').trans
      (w005232 _ (by
        simp only [w659906.w910599, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (w465604 r)))))
  · rw [hz, map_mul, AlgHom.map_det, AlgHom.map_det]
    have h1 : (aeval fun t => x' (e t)).mapMatrix w271790 =
        Matrix.of fun l c : Fin V.length => v107705.val x' ((w056596.getD c []).getD l []) := by
      ext l c
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w271790]
      exact w485287 e _ (w195095 _ (hM c l).1) x'
    have h2 : (aeval fun t => x' (e t)).mapMatrix
        (Matrix.of fun i j : Fin V.length => pderiv (Sum.inr (Sum.inr j)) (ρ i)) =
        Matrix.of fun r l : Fin V.length =>
          v107705.val x' ((R.getD r []).v187407 ((U ++ V).getD (n + l) 0)) := by
      ext r l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ρ]
      exact w197245 _ _ (w286941 _ (w465604 r))
    rw [h1, h2, mul_comm, ← Matrix.det_mul, w112325, Matrix.det_one]
  · rw [hz, eq_top_iff, ← htop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    have ht : (t : ℕ) < T.length := by have := t.isLt; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := w137398 _ (List.getElem_mem ht)
    have hm : [(false, [T[(t : ℕ)].2.1, (t : ℕ)]), (true, [T[(t : ℕ)].1]),
        (false, [T[(t : ℕ)].2.2])] ∈
        w659906.w910599 (U, V, R, w056596, T) := by
      simp only [w659906.w910599, List.mem_append, List.mem_map]
      exact Or.inr ⟨(T[(t : ℕ)], (t : ℕ)), w287497 ht, rfl⟩
    have h : x' T[(t : ℕ)].2.1 * x' t + (-x' T[(t : ℕ)].1 + x' T[(t : ℕ)].2.2) = 0 := by
      simpa [v107705.val] using w005232 _ hm
    have hmem : ∀ j ∈ U ++ V, x' j ∈ IntermediateField.adjoin ℚ (Set.range fun t => x' (e t)) :=
      fun j hj => by
        obtain ⟨τ, hτ⟩ := w840286 j (Or.inr hj)
        exact IntermediateField.subset_adjoin _ _ ⟨τ, congrArg x' hτ⟩
    have w713276 : x' T[(t : ℕ)].2.1 ≠ 0 := fun h0 => by
      have := w433479 (U, V, R, w056596, T) w005232 h2
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hxt : x' t = (x' T[(t : ℕ)].1 - x' T[(t : ℕ)].2.2) / x' T[(t : ℕ)].2.1 := by
      rw [eq_div_iff w713276]
      linear_combination h
    change x' t ∈ _
    rw [hxt]
    exact div_mem (sub_mem (hmem _ h1) (hmem _ h3)) (hmem _ h2)
  · obtain ⟨hd, hl⟩ := w374166 w271790 (D := E) (B := E)
      (fun l c => (w026941 e (hM c l).2).1)
      (fun l c => (w026941 e (hM c l).2).2)
    obtain ⟨h1, h2⟩ := w906800 ((length_le_encode V).trans w601425)
    exact ⟨hd.trans h1, hl.trans h2⟩

private lemma w963911 (hL : w173926) {a n : ℕ} (P : w706430) (hP : P.check a (a + n) = true)
    {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) (hW : v107705.val x P.1 = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x i) = ⊤) :
    ∃ J ≤ w184559 (encode P), ∃ A : Fin J → w624375 (fun i : Fin a => x i) n,
      v028727 A ∧ ∀ j, (A j).s ≤ w184559 (encode P) ∧
        (∀ i, w913216 (w184559 (encode P)) (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧
        (∀ i, v992012 (w184559 (encode P)) ((A j).ρ i)) ∧
        v992012 (w184559 (encode P)) (A j).inv := by
  classical
  have w800729 := hP
  simp only [w706430.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at w800729
  obtain ⟨⟨⟨⟨⟨⟨w527015, hD⟩, w618489⟩, hlen⟩, w634210⟩, w342589⟩, hQ⟩ := w800729
  set N := a + n with hN
  set E := encode P with hE
  let x' : ℕ → K := fun j => if j ≤ N then x j else
    ((P.2.1[j - (N + 1)]?).map fun d => v107705.val x d.2 / v107705.val x d.1).getD 0
  have w919654 : ∀ j ≤ N, x' j = x j := fun j hj => ite_eq_left hj
  have w564942 : ∀ d ∈ P.2.1, v107705.val x d.1 ≠ 0 := fun d hd =>
    v422543 hL hx (w313511 (w930198.1 (hD d hd).1).1) (w930198.1 (hD d hd).1).2
  have w963259 : ∀ p : v107705, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) → v107705.val x' p = v107705.val x p :=
    fun p hp => w282254 fun m hm i hi => w919654 i (by have := hp m hm i hi; omega)
  have w800715 : ∀ p : v107705, (∀ m ∈ p, ∀ i ∈ m.2, i < N) → ∀ m ∈ p, ∀ i ∈ m.2, i < N + 1 :=
    fun p hp m hm i hi => by have := hp m hm i hi; omega
  have heq : ∀ q ∈ P.equations N, v107705.val x' q = 0 := by
    intro q hq
    simp only [w706430.equations, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨d, i⟩, hdi, rfl⟩
    · rw [w963259 _ (w313511 w527015)]
      exact hW
    · have h1 := List.mem_zipIdx_iff_getElem?.1 hdi
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? h1
      have hxi : x' (N + 1 + i) = v107705.val x d.2 / v107705.val x d.1 := by
        simp only [x']
        rw [ite_eq_right (by omega), show N + 1 + i - (N + 1) = i by omega, h1]
        rfl
      have w573381 : v107705.val x' [(false, [N + 1 + i])] = x' (N + 1 + i) := by simp [v107705.val]
      rw [v701206 hL, v939105 hL, w573381, hxi, w963259 _ (w313511 (hD d hdm).2),
        w963259 _ (w800715 _ (w313511 (w930198.1 (hD d hdm).1).1)), mul_div_assoc',
        mul_div_cancel_left₀ _ (w564942 d hdm), sub_self]
  have w005232 : ∀ q ∈ P.w910599, v107705.val x' q = 0 := by
    intro q hq
    obtain ⟨r, hr⟩ := w405067 w342589 hq
    obtain ⟨hs, hz⟩ := hQ _ hr
    have h1 := w380972 hL x' hz
    rw [v701206 hL, v939105 hL, w128023 hL x' _ _ heq, sub_zero] at h1
    have w713276 : v107705.val x' r.1 ≠ 0 := by
      rw [w963259 _ (w800715 _ (w313511 (w930198.1 hs).1))]
      exact v422543 hL hx (w313511 (w930198.1 hs).1) (w930198.1 hs).2
    exact (mul_eq_zero.1 h1).resolve_left w713276
  have w232031 : ∀ C ∈ P.2.2.1, ∀ q ∈ C.w910599, v107705.val x' q = 0 := fun C hC q hq =>
    w005232 q (by
      simp only [w706430.w910599, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨C, hC, hq⟩)
  have w578022 : (gen fun i : Fin (N + 1) => x' i) = ⊤ := by
    have h : (fun i : Fin (N + 1) => x' i) = fun i : Fin (N + 1) => x i :=
      funext fun i => w919654 i (by have := i.isLt; omega)
    rw [h]
    exact htop
  have w120915 : encode P.2.2.1 ≤ E :=
    (w656387 _).trans ((w470958 _).trans (w470958 P))
  have w622404 : ∀ C ∈ P.2.2.1, encode C ≤ E := fun C hC => (w149721 hC).trans w120915
  have hgt : ∀ C ∈ P.2.2.1, ∀ t ∈ C.w083519, N < t := fun C hC t ht => by
    have h := w618489 C hC
    simp only [w659906.v022429, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h.1.1.1.2 t ht).1
  have hquot : ∀ t, N < t → w913216 E (fun i : Fin (N + 1) => x i) (x' t) := by
    intro t ht
    have hxt : x' t =
        ((P.2.1[t - (N + 1)]?).map fun d => v107705.val x d.2 / v107705.val x d.1).getD 0 :=
      ite_eq_right (by omega)
    rcases hd : P.2.1[t - (N + 1)]? with _ | d
    · rw [hxt, hd]
      exact ⟨0, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    · rw [hxt, hd]
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? hd
      have w177687 : encode d ≤ E :=
        (w149721 hdm).trans ((w656387 _).trans (w470958 P))
      have hr : ∀ p : v107705, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) →
          ∀ m ∈ p, ∀ i ∈ m.2, ∃ s : Fin (N + 1), (s : ℕ) = i :=
        fun p hp m hm i hi => ⟨⟨i, hp m hm i hi⟩, rfl⟩
      have h1 := w800715 _ (w313511 (w930198.1 (hD d hdm).1).1)
      have h2 := w313511 (hD d hdm).2
      refine ⟨v107705.val (w689681 Fin.val) d.2, v107705.val (w689681 Fin.val) d.1,
        w574471 _ ((w470958 d).trans w177687),
        w574471 _ ((w656387 d).trans w177687), ?_, ?_⟩
      · rw [w485287 _ _ (hr _ h1) x]
        exact w564942 d hdm
      · rw [w485287 _ _ (hr _ h1) x, w485287 _ _ (hr _ h2) x]
        simp only [Option.map_some, Option.getD_some]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (w564942 d hdm)]
  have hch : ∀ j : Fin P.2.2.1.length, ∃ A : w624375 (fun i : Fin a => x i) n, A.s ≤ E ∧
      (∀ i, ∃ t ∈ (P.2.2.1[j]).w083519, A.x i = x' t) ∧ (∀ i, v992012 E (A.ρ i)) ∧
      v992012 (w184559 E) A.inv := fun j =>
    w196662 hL x' _ (fun i => w919654 i (by have := i.isLt; omega)) _
      (w618489 _ (List.getElem_mem _)) (w232031 _ (List.getElem_mem _)) w578022
      (w622404 _ (List.getElem_mem _))
  choose A hAs hAx w583792 w197592 using hch
  refine ⟨P.2.2.1.length, (length_le_encode _).trans (w120915.trans (w010005 E)), A, ?_,
    fun j => ⟨(hAs j).trans (w010005 E), fun i => ?_,
      fun i => w586498 (w010005 E) (w583792 j i), w197592 j⟩⟩
  · intro O hO
    by_contra hno
    have w670016 : ∀ j, ∃ i, (A j).x i ∉ O := fun j => by
      by_contra h
      exact hno ⟨j, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have w373821 : ∀ l ∈ P.2.2.1.map (fun C => C.w083519.map (· + 1)),
        ∃ t ∈ l, ∃ u, t = u + 1 ∧ x' u * x' (u + 1) = 1 ∧ x' u ∉ O := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨i, hi⟩ := w670016 ⟨j, hj⟩
      obtain ⟨t, ht, hxt⟩ := hAx ⟨j, hj⟩ i
      exact ⟨t + 1, List.mem_map.2 ⟨t, ht, rfl⟩, t, rfl,
        w433479 _ (w232031 _ (List.getElem_mem _)) ht, hxt ▸ hi⟩
    obtain ⟨ch, hch, w220838⟩ := w386477 _ _ w373821
    obtain ⟨w321856, w144612⟩ := w405067 hlen hch
    obtain ⟨⟨w890153, hus⟩, w295639⟩ := w634210 _ w144612
    have w463919 : w321856 ∈ P.2.2.2.1 := (List.of_mem_zip w144612).1
    have w107972 : v107705.val x' w321856.1 = v107705.val x' w321856.2 := by
      rw [← sub_eq_zero, ← v701206 hL]
      exact w005232 _ (by
        simp only [w706430.w910599, List.mem_append, List.mem_map]
        exact Or.inr ⟨w321856, w463919, rfl⟩)
    have w740289 : ∀ i < a, x' i ∈ O := fun i hi => by
      rw [w919654 i (by omega)]
      exact hO _ (IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩)
    have hlt : O.valuation (v107705.val x' w321856.2) < 1 := by
      refine w266726 O x' w321856.2 fun m hm => ⟨fun i hi => ?_, ?_⟩
      · rcases w540676.1 hus m hm i hi with h | h
        · exact (O.valuation_le_one_iff _).2 (w740289 i h)
        · obtain ⟨u, rfl, hu1, hu2⟩ := w220838 i h
          exact (w779784 O hu1 hu2).le
      · obtain ⟨i, hi, hai⟩ := w295639 m hm
        refine ⟨i, hi, ?_⟩
        rcases w540676.1 hus m hm i hi with h | h
        · omega
        · obtain ⟨u, rfl, hu1, hu2⟩ := w220838 i h
          exact w779784 O hu1 hu2
    have w211270 : ∀ m ∈ w321856.1, ∀ i ∈ m.2, i < a := w313511 (w930198.1 w890153).1
    have hS : v107705.val x' w321856.1 ∈ gen (fun i : Fin a => x i) := w510790 _ fun m hm i hi => by
      rw [w919654 i (by have := w211270 m hm i hi; omega)]
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i, w211270 m hm i hi⟩, rfl⟩
    have w713276 : v107705.val x' w321856.1 ≠ 0 := by
      have hN' : ∀ m ∈ w321856.1, ∀ i ∈ m.2, i < N := fun m hm i hi => by
        have := w211270 m hm i hi; omega
      rw [w963259 _ (w800715 _ hN')]
      exact v422543 hL hx hN' (w930198.1 w890153).2
    have hinv : O.valuation (v107705.val x' w321856.1)⁻¹ ≤ 1 :=
      (O.valuation_le_one_iff _).2 (hO _ (inv_mem hS))
    have h1 : O.valuation (v107705.val x' w321856.1 * (v107705.val x' w321856.1)⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (v107705.val x' w321856.1) * O.valuation (v107705.val x' w321856.1)⁻¹
          ≤ O.valuation (v107705.val x' w321856.1) * 1 := mul_le_mul_right hinv _
        _ < 1 := by rw [mul_one, w107972]; exact hlt
    rw [mul_inv_cancel₀ w713276, map_one] at h1
    exact lt_irrefl _ h1
  · obtain ⟨t, ht, hxt⟩ := hAx j i
    rw [hxt]
    exact w811623 (w010005 E) (hquot t (hgt _ (List.getElem_mem _) t ht))

theorem w038418 : w707353 := by
  intro hL G G' hG a n w c hc K _ _ x hx hw htop
  simp only [w058978, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨w728137, w264725⟩ := hc
  have h0 := w380972 hL x w728137
  rw [v701206 hL, hw, zero_sub, neg_eq_zero, w889135 hL] at h0
  obtain ⟨P, hPc, hP0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨J, w513829, A, hA, w128235⟩ := w963911 hL P (w264725 P hPc) x hx hP0 htop
  have hg : w184559 (encode P) ≤ G' (encode c) := by
    obtain ⟨⟨_, w619423⟩, hlift⟩ := hG
    have w547274 : ∀ b, b ≤ G b := fun b =>
      (show b ≤ b + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans (w619423 b))
    have w571671 : ∀ m, G^[2] (encode c) ≤ G^[m + 2] (encode c) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h5 := Function.iterate_succ_apply' G (m + 2) (encode c)
        rw [show m + 1 + 2 = (m + 2).succ by omega, h5]
        exact ih.trans (w547274 _)
    have hP : encode P ≤ encode c := w149721 hPc
    refine le_trans ?_ ((w571671 97).trans (hlift _))
    change w184559 (encode P) ≤ G (G (encode c))
    have h4 : (encode P + 2) ^ (encode P + 2) ≤ (encode c + 2) ^ (encode c + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc w184559 (encode P) ≤ ((encode c + 2) ^ (encode c + 2)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ (G (encode c)) ^ 2 := Nat.pow_le_pow_left (w619423 _) 2
      _ ≤ (G (encode c) + 2) ^ (G (encode c) + 2) :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (encode c)) := w619423 _
  intro g
  exact ⟨J, w513829.trans hg, A, hA, fun j => ⟨(w128235 j).1.trans hg, fun i => w811623 hg ((w128235 j).2.1 i),
    fun i => w586498 hg ((w128235 j).2.2.1 i), w586498 hg (w128235 j).2.2.2⟩⟩

end w439130.V.w052580
