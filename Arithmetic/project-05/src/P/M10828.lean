module

public import P.M09024

@[expose] public section

noncomputable section

namespace w439130.V.w052580.w971130

open MvPolynomial Encodable w439130.V.w618655

section Values

variable {R : Type} [CommRing R]

lemma w613001 (x : ℕ → R) : v107705.val x [] = 0 := by simp [v107705.val]

lemma w107883 (x : ℕ → R) (m : Bool × List ℕ) (p : v107705) :
    v107705.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + v107705.val x p := by
  simp [v107705.val]

lemma w887634 (x : ℕ → R) (p q : v107705) :
    v107705.val x (p ++ q) = v107705.val x p + v107705.val x q := by
  simp [v107705.val]

lemma v146486 {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : ℕ → R) (p : v107705) : f (v107705.val x p) = v107705.val (fun i => f (x i)) p := by
  induction p with
  | nil => simp [w613001]
  | cons m p ih =>
    rw [w107883, w107883, map_add, map_mul, ih, map_list_prod, List.map_map]
    split_ifs <;> simp [Function.comp_def]

lemma w282254 {x x' : ℕ → R} {p : v107705} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = x' i) :
    v107705.val x p = v107705.val x' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [w107883, w107883, List.map_congr_left (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma w748205 (x : ℕ → R) (p : v107705) :
    v107705.val x p = aeval x (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  rw [v146486]
  simp

lemma w727006 (hL : w173926) (p q : v107705) :
    v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p.v121055 q) = v107705.val X p - v107705.val X q ∧
    v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = v107705.val X p * v107705.val X q ∧
    (∀ l, v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p.v187407 l) = pderiv l (v107705.val X p)) ∧
    (p.v450230 = true ↔ v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0) :=
  ⟨(hL p q).2.1, (hL p q).2.2.1, (hL p q).2.2.2.1, (hL p q).2.2.2.2.1⟩

lemma v701206 (hL : w173926) (x : ℕ → R) (p q : v107705) :
    v107705.val x (p.v121055 q) = v107705.val x p - v107705.val x q := by
  rw [w748205, (w727006 hL p q).1, map_sub, ← w748205, ← w748205]

lemma v939105 (hL : w173926) (x : ℕ → R) (p q : v107705) :
    v107705.val x (p.mul q) = v107705.val x p * v107705.val x q := by
  rw [w748205, (w727006 hL p q).2.1, map_mul, ← w748205, ← w748205]

lemma w572598 (hL : w173926) (x : ℕ → R) (p : v107705) (l : ℕ) :
    v107705.val x (p.v187407 l) = aeval x (pderiv l (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p)) := by
  rw [w748205, (w727006 hL p p).2.2.1]

lemma w380972 (hL : w173926) (x : ℕ → R) {p : v107705}
    (h : p.v450230 = true) : v107705.val x p = 0 := by
  rw [w748205, (w727006 hL p p).2.2.2.1 h, map_zero]

lemma w887693 (hL : w173926) {p : v107705} (h : p.v450230 = false) :
    v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p ≠ 0 := fun h0 => by
  rw [← (w727006 hL p p).2.2.2] at h0
  simp [h0] at h

lemma w954576 (hL : w173926) (x : ℕ → R) : ∀ p q : List v107705,
    v107705.val x (v107705.v580090 p q) =
      ∑ l ∈ Finset.range p.length, v107705.val x (p.getD l []) * v107705.val x (q.getD l [])
  | [], q => by simp [v107705.v580090, w613001]
  | a :: p, [] => by simp [v107705.v580090, w613001]
  | a :: p, b :: q => by
    rw [show v107705.v580090 (a :: p) (b :: q) = a.mul b ++ v107705.v580090 p q by simp [v107705.v580090],
      w887634, v939105 hL, w954576 hL x p q, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma w238740 {α : Type} (l : List α) (d : α) (k : ℕ) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rcases lt_or_ge k l.length with h | h
  · exact Or.inl (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

lemma w128023 (hL : w173926) (x : ℕ → R) (p q : List v107705)
    (hq : ∀ b ∈ q, v107705.val x b = 0) : v107705.val x (v107705.v580090 p q) = 0 := by
  rw [w954576 hL]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases w238740 q [] l with h | h
  · rw [hq _ h, mul_zero]
  · rw [h, w613001, mul_zero]

lemma w889135 (hL : w173926) (x : ℕ → R) (l : List w706430) :
    v107705.val x (l.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (l.map fun P => v107705.val x P.1).prod := by
  induction l with
  | nil => simp [v107705.val]
  | cons P l ih => rw [List.foldr_cons, v939105 hL, ih, List.map_cons, List.prod_cons]

end Values

open Classical in
def w689681 {ι : Type} (e : ι → ℕ) (i : ℕ) : MvPolynomial ι ℤ :=
  if h : ∃ t, e t = i then X h.choose else 0

lemma w182704 {ι : Type} (e : ι → ℕ) (p : v107705)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) :
    rename e (v107705.val (w689681 e) p) = v107705.val X p := by
  rw [v146486]
  exact w282254 fun m hm i hi => by
    rw [w689681, dite_eq_left_of_eq_true (eq_true (hp m hm i hi)), rename_X,
      (hp m hm i hi).choose_spec]

lemma w485287 {ι R : Type} [CommRing R] (e : ι → ℕ) (p : v107705)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) (z : ℕ → R) :
    aeval (fun t => z (e t)) (v107705.val (w689681 e) p) = v107705.val z p := by
  rw [show (fun t => z (e t)) = z ∘ e from rfl, ← aeval_rename, w182704 e p hp,
    ← w748205]

section w991617

variable {σ : Type}

def w761631 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma w252103 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    w761631 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    simp [ha]

lemma w804425 (P Q : MvPolynomial σ ℤ) :
    w761631 (P + Q) ≤ w761631 P + w761631 Q := by
  classical
  rw [w252103 (s := P.support ∪ Q.support) support_add,
    w252103 (s := P.support ∪ Q.support) Finset.subset_union_left,
    w252103 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma w612560 (P : MvPolynomial σ ℤ) : w761631 (-P) = w761631 P := by
  simp [w761631, support_neg]

lemma w555248 (d : σ →₀ ℕ) (c : ℤ) : w761631 (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [w761631, hc]
  · simp [w761631, support_monomial, hc]

lemma w155523 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w761631 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w761631 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w761631]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w804425 _ _).trans (by omega)

lemma w360082 (P Q : MvPolynomial σ ℤ) :
    w761631 (P * Q) ≤ w761631 P * w761631 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h]
  refine (w155523 _ _).trans ?_
  calc ∑ a ∈ P.support, w761631 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (w155523 _ _).trans
          (by simp [w555248, Int.natAbs_mul])
    _ = w761631 P * w761631 Q := by rw [w761631, w761631, Finset.sum_mul_sum]

lemma w367157 : w761631 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', w555248]
  rfl

lemma w191456 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w761631 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w761631 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w367157]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w360082 _ _).trans (Nat.mul_le_mul_left _ ih)

lemma w374166 {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ)) {D B : ℕ}
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hB : ∀ i j, w761631 (M i j) ≤ B) :
    M.det.totalDegree ≤ s * D ∧ w761631 M.det ≤ s.factorial * B ^ s := by
  have w997474 : ∀ (σ' : Equiv.Perm (Fin s)) (Q : MvPolynomial σ ℤ),
      (Equiv.Perm.sign σ' • Q).totalDegree = Q.totalDegree ∧
        w761631 (Equiv.Perm.sign σ' • Q) = w761631 Q := by
    intro σ' Q
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;>
      simp [h, Units.smul_def, totalDegree_neg, w612560]
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
    rw [(w997474 σ' _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hD _ _
      _ = s * D := by simp
  · refine (w155523 _ _).trans ?_
    calc ∑ σ' : Equiv.Perm (Fin s), w761631 (Equiv.Perm.sign σ' • ∏ i, M (σ' i) i)
        ≤ ∑ w654379 : Equiv.Perm (Fin s), B ^ s := Finset.sum_le_sum fun σ' _ => by
          rw [(w997474 σ' _).2]
          refine (w191456 _ _).trans ?_
          simpa using Finset.prod_le_pow_card Finset.univ _ B fun i _ => hB (σ' i) i
      _ = s.factorial * B ^ s := by simp [Fintype.card_perm]

lemma w586498 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

lemma w697241 (e : σ → ℕ) (L : List ℕ) :
    ((L.map (w689681 e)).prod).totalDegree ≤ L.length ∧
      w761631 (L.map (w689681 e)).prod ≤ 1 := by
  induction L with
  | nil => simp [w367157]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    have hi : (w689681 e i).totalDegree ≤ 1 ∧ w761631 (w689681 e i) ≤ 1 := by
      unfold w689681
      split_ifs
      · exact ⟨(totalDegree_X _).le, by rw [X, w555248]; rfl⟩
      · simp [w761631]
    refine ⟨(totalDegree_mul _ _).trans ?_, (w360082 _ _).trans ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using Nat.mul_le_mul hi.2 ih.2

lemma w700947 (e : σ → ℕ) (E : ℕ) : ∀ p : v107705, (∀ m ∈ p, m.2.length ≤ E) →
    (v107705.val (w689681 e) p).totalDegree ≤ E ∧ w761631 (v107705.val (w689681 e) p) ≤ p.length
  | [], _ => by simp [w613001, w761631]
  | m :: p, h => by
    obtain ⟨h1, h2⟩ := w697241 e m.2
    obtain ⟨h3, h4⟩ := w700947 e E p fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hs : ((if m.1 then -1 else 1) * (m.2.map (w689681 e)).prod).totalDegree ≤ E ∧
        w761631 ((if m.1 then -1 else 1) * (m.2.map (w689681 e)).prod) ≤ 1 := by
      split_ifs
      · rw [neg_one_mul, totalDegree_neg, w612560]; exact ⟨h1.trans hm, h2⟩
      · rw [one_mul]; exact ⟨h1.trans hm, h2⟩
    rw [w107883]
    refine ⟨(totalDegree_add _ _).trans (max_le hs.1 h3), (w804425 _ _).trans ?_⟩
    simp only [List.length_cons]; omega

end w991617

lemma w149721 {α : Type} [Encodable α] {a : α} : ∀ {l : List α}, a ∈ l →
    encode a ≤ encode l
  | b :: l, h => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (w149721 h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

lemma w656387 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.1 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.left_le_pair _ _

lemma w470958 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.2 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.right_le_pair _ _

lemma w026941 {σ : Type} (e : σ → ℕ) {p : v107705} {E : ℕ} (h : encode p ≤ E) :
    (v107705.val (w689681 e) p).totalDegree ≤ E ∧ w761631 (v107705.val (w689681 e) p) ≤ E := by
  obtain ⟨h1, h2⟩ := w700947 e E p fun m hm =>
    (length_le_encode _).trans ((w470958 m).trans ((w149721 hm).trans h))
  exact ⟨h1, h2.trans ((length_le_encode p).trans h)⟩

lemma w574471 {σ : Type} (e : σ → ℕ) {p : v107705} {E : ℕ} (h : encode p ≤ E) :
    v992012 E (v107705.val (w689681 e) p) :=
  ⟨(w026941 e h).1, (w026941 e h).2.trans Nat.lt_two_pow_self.le⟩

def w184559 (E : ℕ) : ℕ := ((E + 2) ^ (E + 2)) ^ 2

lemma w010005 (E : ℕ) : E ≤ w184559 E := by
  unfold w184559
  calc E ≤ E + 2 := by omega
    _ ≤ (E + 2) ^ (E + 2) := Nat.le_self_pow (by omega) _
    _ ≤ ((E + 2) ^ (E + 2)) ^ 2 := Nat.le_self_pow (by omega) _

lemma w906800 {E s : ℕ} (hs : s ≤ E) :
    s * E ≤ w184559 E ∧ s.factorial * E ^ s ≤ 2 ^ w184559 E := by
  have hA : E ≤ (E + 2) ^ (E + 2) :=
    (show E ≤ E + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have h1 : s.factorial ≤ (E + 2) ^ (E + 2) :=
    (Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left (by omega) s).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : E ^ s ≤ (E + 2) ^ (E + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold w184559; rw [sq]; exact Nat.mul_le_mul (hs.trans hA) hA
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold w184559; rw [sq]; exact Nat.mul_le_mul h1 h2

lemma w811623 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := hx
  exact ⟨p, q, w586498 h hp, w586498 h hq, h1, h2⟩

lemma w540676 {a : ℕ} {L : List ℕ} {p : v107705} :
    p.w692196 a L = true ↔ ∀ m ∈ p, ∀ i ∈ m.2, i < a ∨ i ∈ L := by
  simp [v107705.w692196]

lemma w313511 {a : ℕ} {p : v107705} (h : p.w692196 a [] = true) :
    ∀ m ∈ p, ∀ i ∈ m.2, i < a := fun m hm i hi => by
  simpa using w540676.1 h m hm i hi

lemma w930198 {a : ℕ} {p : v107705} :
    p.v551558 a = true ↔ p.w692196 a [] = true ∧ p.v450230 = false := by
  simp [v107705.v551558]

lemma v422543 (hL : w173926) {N : ℕ} {K : Type} [Field K] [CharZero K] {x : ℕ → K}
    (hx : AlgebraicIndependent ℚ fun i : Fin N => x i) {p : v107705}
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) (hz : p.v450230 = false) : v107705.val x p ≠ 0 := by
  have hr : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t : Fin N, (t : ℕ) = i := fun m hm i hi =>
    ⟨⟨i, hp m hm i hi⟩, rfl⟩
  have hQ : v107705.val (w689681 (Fin.val : Fin N → ℕ)) p ≠ 0 := fun h =>
    w887693 hL hz (by rw [← w182704 _ p hr, h, map_zero])
  rw [← w485287 _ p hr x]
  intro h0
  apply hQ
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) (v107705.val (w689681 (Fin.val : Fin N → ℕ)) p) = 0 :=
    algebraicIndependent_iff.1 hx _ (by rw [aeval_map_algebraMap]; exact h0)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hm, map_zero])

lemma w510790 {K : Type} [Field K] [CharZero K] (S : IntermediateField ℚ K) {x : ℕ → K} {p : v107705}
    (h : ∀ m ∈ p, ∀ i ∈ m.2, x i ∈ S) : v107705.val x p ∈ S := by
  induction p with
  | nil => rw [w613001]; exact zero_mem S
  | cons m p ih =>
    rw [w107883]
    refine add_mem (mul_mem ?_ (list_prod_mem ?_))
      (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    · split_ifs
      · exact neg_mem (one_mem S)
      · exact one_mem S
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact h m List.mem_cons_self i hi

lemma w051384 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) : O.valuation (L.map x).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_le_one' (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma w291467 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) (h' : ∃ i ∈ L, O.valuation (x i) < 1) :
    O.valuation (L.map x).prod < 1 := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h'; simp at hi
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hL' : ∀ j ∈ L, O.valuation (x j) ≤ 1 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, hj, w350317⟩ := h'
    rcases List.mem_cons.1 hj with rfl | hj
    · calc O.valuation (x j) * O.valuation (L.map x).prod ≤ O.valuation (x j) * 1 :=
            mul_le_mul_right (w051384 O x L hL') _
        _ < 1 := by rwa [mul_one]
    · calc O.valuation (x i) * O.valuation (L.map x).prod ≤ 1 * O.valuation (L.map x).prod :=
            mul_le_mul_left (h i List.mem_cons_self) _
        _ < 1 := by rw [one_mul]; exact ih hL' ⟨j, hj, w350317⟩

lemma w266726 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K) :
    ∀ p : v107705, (∀ m ∈ p, (∀ i ∈ m.2, O.valuation (x i) ≤ 1) ∧ ∃ i ∈ m.2, O.valuation (x i) < 1) →
      O.valuation (v107705.val x p) < 1
  | [], _ => by simp [w613001]
  | m :: p, h => by
    rw [w107883]
    refine Valuation.map_add_lt _ ?_
      (w266726 O x p fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    rw [map_mul]
    have h1 : O.valuation (if m.1 then (-1 : K) else 1) = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact w291467 O x m.2 (h m List.mem_cons_self).1 (h m List.mem_cons_self).2

lemma w779784 {K : Type} [Field K] (O : ValuationSubring K) {b c : K}
    (h : b * c = 1) (hb : b ∉ O) : O.valuation c < 1 := by
  have h1 : 1 < O.valuation b := lt_of_not_ge fun h' => hb ((O.valuation_le_one_iff b).1 h')
  by_contra h2'
  have h2 := not_lt.1 h2'
  have h3 : O.valuation b * O.valuation c = 1 := by rw [← map_mul, h, map_one]
  have h4 : O.valuation b ≤ O.valuation b * O.valuation c := le_mul_of_one_le_right' h2
  rw [h3] at h4
  exact absurd h1 (not_lt.2 h4)

lemma w386477 {α : Type} (B : α → Prop) : ∀ L : List (List α),
    (∀ l ∈ L, ∃ t ∈ l, B t) → ∃ ch ∈ L.sections, ∀ t ∈ ch, B t
  | [], _ => ⟨[], by simp, by simp⟩
  | l :: L, h => by
    obtain ⟨t, ht, hB⟩ := h l List.mem_cons_self
    obtain ⟨ch, hch, hB'⟩ := w386477 B L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨t :: ch, List.mem_sections.2 (List.Forall₂.cons ht (List.mem_sections.1 hch)), ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hB, hB' u hu]

lemma w405067 {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {b : β} (hb : b ∈ l') : ∃ a, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨l[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩

lemma w287497 {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

lemma w433479 {K : Type} [Field K] (C : w659906) {x' : ℕ → K}
    (w005232 : ∀ q ∈ C.w910599, v107705.val x' q = 0) {t : ℕ} (ht : t ∈ C.w083519) :
    x' t * x' (t + 1) = 1 := by
  have hm : [(false, [t, t + 1]), (true, [])] ∈ C.w910599 := by
    simp only [w659906.w910599, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)))
  have h := w005232 _ hm
  simp [v107705.val] at h
  linear_combination h

end w439130.V.w052580.w971130
