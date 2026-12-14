module
public import P.M03602

@[expose] public section

noncomputable section

namespace w439130.w611278

namespace w344511

open MvPolynomial

def w495771 {β : Type} (L : List β) (k : ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]]
    (fun _ acc => L.flatMap fun a => acc.map (List.cons a)) k

theorem w187182 {β : Type} (L : List β) :
    ∀ l : List β, (∀ x ∈ l, x ∈ L) → l ∈ w495771 L l.length
  | [], _ => by simp [w495771]
  | a :: l, h => by
    change a :: l ∈ L.flatMap fun b => (w495771 L l.length).map (List.cons b)
    exact List.mem_flatMap.2 ⟨a, h a (by simp), List.mem_map.2
      ⟨l, w187182 L l (fun x hx => h x (by simp [hx])), rfl⟩⟩

theorem w670099 {β : Type} [Primcodable β] :
    Primrec₂ (w495771 : List β → ℕ → List (List β)) :=
  Primrec.nat_rec' (f := fun p : List β × ℕ => p.2) (g := fun _ => ([[]] : List (List β)))
    (h := fun p q => p.1.flatMap fun a => q.2.map (List.cons a)) Primrec.snd (Primrec.const _)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

def w649857 (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map (Denumerable.ofNat ℤ)

theorem w783470 : Primrec w649857 :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂

theorem w473936 {s : ℕ} {a : ℤ} (h : |a| ≤ s) : Encodable.encode a < 2 * s + 1 := by
  have he : ∀ b : ℤ, Encodable.encode b = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat b) :=
    fun _ => rfl
  rw [he]
  rcases a with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    have : (n : ℤ) ≤ s := by simpa using h
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    have h2 : |Int.negSucc n| = (n : ℤ) + 1 := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    have : (n : ℤ) + 1 ≤ s := h2 ▸ h
    omega

theorem w999926 {s : ℕ} {a : ℤ} (h : |a| ≤ s) : a ∈ w649857 s :=
  List.mem_map.2
    ⟨Encodable.encode a, List.mem_range.2 (w473936 h), Denumerable.ofNat_encode a⟩

def w251618 (n s : ℕ) : List (List ℕ) := w495771 (List.range (s + 1)) n

def w019155 (n s : ℕ) : List (List ℕ × ℤ) :=
  (w251618 n s).flatMap fun e => (w649857 s).map fun a => (e, a)

def w003438 (n s : ℕ) : List w310290 :=
  (List.range ((w251618 n s).length + 1)).flatMap (w495771 (w019155 n s))

def w538280 (s : ℕ) : List (ℕ × List w310290) :=
  (List.range (s + 1)).flatMap fun n =>
    ((List.range (s + 1)).flatMap (w495771 (w003438 n s))).map fun l => (n, l)

theorem w660502 : Primrec₂ w251618 :=
  w670099.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst

theorem w215943 : Primrec₂ w019155 :=
  Primrec.list_flatMap w660502
    (Primrec.list_map (w783470.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem w457280 : Primrec₂ w003438 :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp w660502)))
    (w670099.comp (w215943.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem w763484 : Primrec w538280 :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (w670099.comp
          (w457280.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

def w086542 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : w310290 :=
  p.support.toList.map fun d : Fin n →₀ ℕ => (List.ofFn (d : Fin n → ℕ), p.coeff d)

theorem w497824 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    (w086542 p).v324270 n = p := by
  have w220495 : ∀ d : Fin n →₀ ℕ, C (p.coeff d) * ∏ i : Fin n, X i ^ (List.ofFn d).getD i 0 =
      monomial d (p.coeff d) := by
    intro d
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  unfold w310290.v324270 w086542
  rw [List.map_map]
  simp only [Function.comp_def, w220495]
  rw [Finset.sum_map_toList, support_sum_monomial_coeff]

theorem w811197 {n s : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (h : ∀ d ∈ p.support, (∀ i, d i ≤ s) ∧ |p.coeff d| ≤ s) : w086542 p ∈ w003438 n s := by
  classical
  have w354342 : ∀ d ∈ p.support, List.ofFn (d : Fin n → ℕ) ∈ w251618 n s := by
    intro d hd
    have := w187182 (List.range (s + 1)) (List.ofFn (d : Fin n → ℕ)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (Nat.lt_succ_of_le ((h d hd).1 i)))
    simpa [w251618] using this
  have hcard : p.support.card ≤ (w251618 n s).length := by
    calc p.support.card = (p.support.image fun d : Fin n →₀ ℕ => List.ofFn (d : Fin n → ℕ)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            DFunLike.coe_injective (List.ofFn_injective hab)).symm
      _ ≤ (w251618 n s).toFinset.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (w354342 d hd)
      _ ≤ _ := List.toFinset_card_le _
  refine List.mem_flatMap.2 ⟨(w086542 p).length, ?_, w187182 _ _ ?_⟩
  · simpa [w086542, Nat.lt_succ_iff] using hcard
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hd' := Finset.mem_toList.1 hd
    exact List.mem_flatMap.2 ⟨_, w354342 d hd', List.mem_map.2 ⟨_, w999926 (h d hd').2, rfl⟩⟩

theorem w928019 {s n : ℕ} {l : List w310290} (hn : n ≤ s) (hl : l.length ≤ s)
    (h : ∀ c ∈ l, c ∈ w003438 n s) : (n, l) ∈ w538280 s :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (Nat.lt_succ_of_le hn), List.mem_map.2
    ⟨l, List.mem_flatMap.2 ⟨l.length, List.mem_range.2 (Nat.lt_succ_of_le hl),
      w187182 _ l h⟩, rfl⟩⟩

end w344511

end w439130.w611278
