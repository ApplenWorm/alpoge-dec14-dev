module
public import P.M70309
public import P.M35996
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v633830
open w351061 NumberField MvPolynomial Module
open w439130.w966260.w930355 (v721114 w848758 w526300 w856059 w748342 w289370 w673611)

private theorem w920146 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : v721114 2 a P) (hab : a ≤ b) :
    v721114 2 b P :=
  (w848758 σ 2 a b P 0 le_rfl).1 h hab

private theorem w165458 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : v721114 2 b P) (l : List σ) :
    v721114 2 (2 ^ l.length * b) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    have := (w848758 σ 2 0 (2 ^ l.length * b) _ 0 le_rfl).2.2.2.2.1 i ih
    simpa [List.foldr, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

private theorem w723486 {σ τ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : v721114 2 b P) {f : σ → τ}
    (hf : Function.Injective f) : v721114 2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : w526300 (rename f P) = w526300 P := by
    unfold w526300
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

private theorem w469819 {α β : Type} {b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : v721114 2 b P)
    (m : α →₀ ℕ) : v721114 2 b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have w795580 : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (w795580 n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold w526300
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

private theorem w299399 {G G' : ℕ → ℕ} (hG : Lift G G') {g k b i : ℕ} (hk : k ≤ b) (hb : b ≤ G^[i] g)
    (hi : i ≤ 96) : 2 ^ k * b ≤ G' g := by
  have h1 : 2 ^ k ≤ G^[i + 1] g := (Nat.pow_le_pow_right (by norm_num) hk).trans (hG.1.w089393 hb)
  have h2 : b ≤ G^[i + 1] g := hG.1.up hb (Nat.le_succ i)
  exact hG.le (hG.1.v904578 h1 h2) (by omega)

private theorem w744713 {α β F : Type} [CommRing F] (c : α → F) (i : β) (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem w450290 {α β F : Type} [CommRing F] (c : α → F) (l : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
      l.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr]; rw [w744713, ih]

private theorem w385572 {α α' β β' F : Type} [CommRing F] (c : α' → F) (f : α → α') (g : β → β')
    (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α' ⊕ β' → MvPolynomial β' F) (rename (Sum.map f g) Q) =
      rename g (aeval (Sum.elim (fun a => C (c (f a))) X : α ⊕ β → MvPolynomial β F) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with a | b <;> simp [hp]

private theorem w420331 {α β F : Type} [Field F] (c : α → F) (t : β → F) (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval t (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) Q) = aeval (Sum.elim c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem w825596 {α β F : Type} [CommRing F] (c : α → F) (P : MvPolynomial (α ⊕ β) ℤ) :
    map (aeval c : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (sumAlgEquiv ℤ β α (rename Sum.swap P)) =
      aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem w302445 {α β F : Type} [CommRing F] (f : α → MvPolynomial β F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial α ℤ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact le_totalDegree hm

private theorem w250610 (w469651 : v468098) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [CharZero F] {S : v750023 σ} {c : S.γ → F} {t : σ → F} (hS : S.v074912 g)
    (w552858 : S.w588642 c t) (H : MvPolynomial (S.U ⊕ S.T) ℤ) (w954584 : v992012 g H) (w757326 : aeval (S.v456095 c t) H = 0)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H ≠ 0) :
    ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G' g) ∧ S'.w588642 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T.card < S.T.card := by
  set μ := aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H with w795119
  obtain ⟨l, j, hl, hE⟩ := w469651 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t μ w552858.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hμ) (by rw [w795119, w420331]; exact w757326)
  have hl' : l.length ≤ g := hl.trans ((w302445 _ (fun i => by
    rcases i with a | b
    · simp
    · simp [totalDegree_X]) H).trans w954584.1)
  have w417284 : g ≤ G^[1] g := hG.1.w016201 1 g
  refine ⟨v750023.mk S.γ S.U S.H (S.T.erase j) (Function.update S.R j (rename (Sum.map Subtype.val Subtype.val)
      (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H))), c, ⟨?_, ?_, ?_⟩, ⟨w552858.1, ?_⟩, fun j' => ⟨j', rfl⟩,
    Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le w417284 (by norm_num))
  · exact fun i => w920146 (hS.2.1 i) (hG.le w417284 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := w165458 w954584 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine w920146 (w723486 hd ?_) (w299399 hG hl' w417284 (by norm_num))
      exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
    · simp only [Function.update_of_ne hi]
      exact w920146 (hS.2.2 i) (hG.le w417284 (by norm_num))
  · have w990265 : (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (Function.update S.R j
        (rename (Sum.map Subtype.val Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i) :
          MvPolynomial σ F)) = Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
            (rename Subtype.val (l.foldr (fun i P => pderiv i P) μ)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [w385572, w450290]
      · simp only [Function.update_of_ne hi]
    exact w990265 ▸ hE

private theorem w719698 (w469651 : v468098) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [Field F] [CharZero F] {S : v750023 σ} {c : S.γ → F} {t : σ → F} (hS : S.v074912 g) (w552858 : S.w588642 c t)
    (H : MvPolynomial (S.U ⊕ S.T) ℤ) (w152520 : H ≠ 0) (w954584 : v992012 g H)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0) :
    ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G' g) ∧ S'.w588642 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T = S.T ∧ S'.U.card < S.U.card := by
  classical
  have w076856 : sumAlgEquiv ℤ S.T S.U (rename Sum.swap H) ≠ 0 := by
    have h1 := (rename_injective (R := ℤ) _ Sum.swap_leftInverse.injective).ne w152520
    rw [map_zero] at h1
    exact fun h => h1 ((sumAlgEquiv ℤ S.T S.U).injective (h.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := ne_zero_iff.mp w076856
  set h := (sumAlgEquiv ℤ S.T S.U (rename Sum.swap H)).coeff α with w799057
  have w513270 : v721114 2 g h :=
    w469819 (w723486 w954584 Sum.swap_leftInverse.injective) α
  have w107972 : aeval (fun u : S.U => c u) h = 0 := by
    have := congrArg (fun p => p.coeff α) (w825596 (fun u : S.U => c u) H)
    rw [coeff_map, hμ] at this
    simpa using this
  obtain ⟨l, j, hl, hE⟩ := w469651 S.γ ℤ F S.U S.H c h w552858.1
    (fun h0 => hα ((map_injective _ (RingHom.injective_int (algebraMap ℤ F))) (h0.trans (map_zero _).symm)))
    w107972
  have w417284 : g ≤ G^[1] g := hG.1.w016201 1 g
  refine ⟨v750023.mk S.γ (S.U.erase j) (Function.update S.H j (rename Subtype.val (l.foldr (fun i P => pderiv i P) h)))
    S.T S.R, c, ⟨?_, ?_, ?_⟩, ⟨hE, w552858.2⟩, fun j' => ⟨j', rfl⟩, rfl, Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le w417284 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact w920146 (w723486 (w165458 w513270 l) Subtype.val_injective)
        (w299399 hG (hl.trans w513270.1) w417284 (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact w920146 (hS.2.1 i) (hG.le w417284 (by norm_num))
  · exact fun i => w920146 (hS.2.2 i) (hG.le w417284 (by norm_num))

private theorem w693739 {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : w991101 U H c) (d : E → F) :
    w991101 (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0) (Sum.elim c d) := by
  classical
  refine ⟨fun i hi => ?_, fun v w573381 hrel => ?_⟩
  · rcases i with j | e
    · simp only [Finset.inl_mem_disjSum] at hi
      simpa [aeval_rename] using h.1 j hi
    · simp at hi
  · have hw : (fun j => v (Sum.inl j)) = 0 := h.2 _ (fun l hl => w573381 _ (by simpa using hl)) fun j hj => by
      have := hrel (Sum.inl j) (by simpa using hj)
      rw [Fintype.sum_sum_type] at this
      simpa [pderiv_rename Sum.inl_injective, aeval_rename, w573381] using this
    funext l
    rcases l with j | e
    · exact congrFun hw j
    · exact w573381 _ (by simp)

private theorem w997628 (w469651 : v468098) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [NumberField F] {S : v750023 σ} {c : S.γ → F} {t : σ → F} (hσ : Fintype.card σ ≤ g)
    (hS : S.v074912 g) (w552858 : S.w588642 c t) (r : ℝ) (P : MvPolynomial S.T F) (hP0 : P ≠ 0) (w513159 : P.totalDegree ≤ g)
    (w627885 : ∀ α, ht (P.coeff α) ≤ r) (w462405 : eval (fun i : S.T => t i) P = 0) :
    ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G' g) ∧ S'.w588642 c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
      S'.T.card < S.T.card := by
  classical
  let E := S.T → Fin (g + 1)
  let dec : E → S.T →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let code : (S.T →₀ ℕ) → E := fun m i => ⟨min (m i) g, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hdc : ∀ m ∈ P.support, dec (code m) = m := fun m hm => by
    ext i
    simp only [dec, code, Finsupp.coe_equivFunOnFinite_symm]
    exact min_eq_left ((w673611 m i).trans ((le_totalDegree hm).trans w513159))
  let d : E → F := fun e => P.coeff (dec e)
  let w300491 : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ :=
    ∑ m ∈ P.support, X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1)
  have w276842 : aeval (Sum.elim (fun a => C (Sum.elim c d a)) X : (S.γ ⊕ E) ⊕ S.T → MvPolynomial S.T F) w300491 = P := by
    conv_rhs => rw [P.as_sum]
    simp only [w300491, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [d, hdc m hm]
    simp [monomial_eq]
  have w425982 : Fintype.card E ≤ G^[2] g := by
    have h1 : Fintype.card E = (g + 1) ^ S.T.card := by simp [E]
    rw [h1]
    refine (Nat.pow_le_pow_right (Nat.succ_pos g) ((Finset.card_le_univ _).trans hσ)).trans ?_
    exact hG.1.v049081 (hG.1.w877084 1 g) (hG.1.w016201 1 g)
  have hb₀ : Fintype.card E + (g + 1) ≤ G^[3] g :=
    hG.1.v707039 w425982 (hG.1.up (hG.1.w877084 1 g) (by norm_num))
  have w966480 : v721114 2 (Fintype.card E + (g + 1)) w300491 := by
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inr : S.T → (S.γ ⊕ E) ⊕ S.T) (monomial m (1 : ℤ))).trans
        ((w439130.w966260.w930355.w652168 m 1).trans ((le_totalDegree hm).trans w513159))
      rw [totalDegree_X]
      omega
    · refine (w856059 _ _).trans ?_
      have w220495 : ∀ m : S.T →₀ ℕ, w526300 (X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1) :
          MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) ≤ 1 := fun m => by
        refine (w748342 _ _).trans ?_
        rw [rename_monomial, w289370]
        have : w526300 (X (Sum.inl (Sum.inr (code m))) : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) = 1 :=
          w289370 _ 1
        rw [this]; rfl
      refine (Finset.sum_le_sum fun m _ => w220495 m).trans ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : P.support.card ≤ Fintype.card E := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card_of_injOn code (fun m _ => Finset.mem_univ _)
          fun m hm m' hm' h => by rw [← hdc m hm, ← hdc m' hm']; exact congrArg dec h
      exact hcard.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  obtain ⟨l, j, hl, hE⟩ := w469651 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t P w552858.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hP0) (by rw [← coe_aeval_eq_eval] at w462405; exact w462405)
  have w417284 : g ≤ G^[1] g := hG.1.w016201 1 g
  refine ⟨v750023.mk (S.γ ⊕ E) (S.U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (S.H j)) 0) (S.T.erase j)
    (Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
      (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) w300491))), Sum.elim c d,
    ⟨?_, ?_, ?_⟩, ⟨w693739 w552858.1 d, ?_⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · rw [Fintype.card_sum]
    exact hG.le (hG.1.v707039 (hS.1.trans (hG.1.w016201 2 g)) w425982) (by norm_num)
  · intro i
    rcases i with i | e
    · exact w920146 (w723486 (hS.2.1 i) Sum.inl_injective) (hG.le w417284 (by norm_num))
    · simp [v992012]
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := w165458 w966480 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine w920146 (w723486 hd (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩))
        (w299399 hG (hl.trans (w513159.trans (by omega))) hb₀ (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact w920146 (w723486 (hS.2.2 i) (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩))
        (hG.le w417284 (by norm_num))
  · have w990265 : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c d j)) X) (Function.update
        (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
          (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) w300491)) i) : MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
          (rename Subtype.val (l.foldr (fun i P => pderiv i P) P)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [w385572]
        simp only [id_eq]
        rw [w450290, w276842]
      · simp only [Function.update_of_ne hi]
        rw [w385572]
        simp
    exact w990265 ▸ hE
  · intro j'
    rcases j' with a | e
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (w627885 _)

theorem w631203 : w587495 := by
  intro w469651 G G' hG g σ F _ _ _ S c t hσ hS w552858
  classical
  refine ⟨fun ⟨H, w152520, w954584, w757326⟩ => ?_, fun r ⟨P, hP0, w513159, w627885, w462405⟩ => w997628 w469651 hG hσ hS w552858 r P hP0 w513159 w627885 w462405⟩
  by_cases hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0
  · obtain ⟨S', c', h1, h2, h3, h4, h5⟩ := w719698 w469651 hG hS w552858 H w152520 w954584 hμ
    exact ⟨S', c', h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · obtain ⟨S', c', h1, h2, h3, h4⟩ := w250610 w469651 hG hS w552858 H w954584 w757326 hμ
    exact ⟨S', c', h1, h2, h3, Or.inl h4⟩

end w439130.V.w618655.v633830
