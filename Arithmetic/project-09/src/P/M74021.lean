module

public import P.M87733
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Core
open w351061 NumberField Height MvPolynomial w439130.V w439130.V.w618655

namespace w878939

def w661807 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma w069857 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    w661807 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

lemma w983077 {τ : Type} (P Q : MvPolynomial τ ℤ) : w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w069857 (P + Q) support_add, w069857 P Finset.subset_union_left,
    w069857 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma w396325 {τ ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) :=
  Finset.le_sum_of_subadditive w661807 (by simp [w661807]) w983077 s f

lemma w979642 {τ : Type} (s : τ →₀ ℕ) (a : ℤ) : w661807 (monomial s a) ≤ a.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h <;> simp [h]

lemma w586498 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (hg : g ≤ g') (h : v992012 g P) : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

lemma w903527 {τ υ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} {f : τ → υ} (hf : Function.Injective f)
    (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

lemma w231464 {τ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial τ ℤ) := ⟨by simp, by simp⟩

lemma w039140 {τ : Type} {e m : τ →₀ ℕ} (h : e ≤ m) : (e.sum fun _ x => x) ≤ m.sum fun _ x => x := by
  have := Finsupp.sum_add_index' (f := e) (g := m - e) (h := fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)
  rw [add_tsub_cancel_of_le h] at this
  omega

def w688669 {τ : Type} : List τ → (τ →₀ ℕ) → (τ →₀ ℕ) × ℕ
  | [], d => (d, 1)
  | i :: ℓ, d => ((w688669 ℓ d).1 - Finsupp.single i 1, (w688669 ℓ d).2 * (w688669 ℓ d).1 i)

lemma w749996 {τ R : Type} [CommSemiring R] (ℓ : List τ) (d : τ →₀ ℕ) (a : R) :
    ℓ.foldr (fun i P => pderiv i P) (monomial d a) = monomial (w688669 ℓ d).1 (a * ((w688669 ℓ d).2 : R)) := by
  induction ℓ with
  | nil => simp [w688669]
  | cons i ℓ ih => rw [List.foldr_cons, ih, pderiv_monomial]; simp [w688669, mul_assoc]

lemma w126600 {τ : Type} (ℓ : List τ) (d : τ →₀ ℕ) : (w688669 ℓ d).1 ≤ d := by
  induction ℓ with
  | nil => exact le_rfl
  | cons i ℓ ih => exact tsub_le_self.trans ih

lemma w175023 {τ : Type} {g : ℕ} (ℓ : List τ) {d : τ →₀ ℕ} (hd : ∀ i, d i ≤ g) :
    (w688669 ℓ d).2 ≤ (g + 1) ^ ℓ.length := by
  induction ℓ with
  | nil => simp [w688669]
  | cons i ℓ ih =>
    rw [List.length_cons, pow_succ]
    exact Nat.mul_le_mul ih ((w126600 ℓ d i).trans ((hd i).trans (Nat.le_succ g)))

lemma w962035 {τ ι R : Type} [CommSemiring R] (ℓ : List τ) (s : Finset ι) (f : ι → MvPolynomial τ R) :
    ℓ.foldr (fun i P => pderiv i P) (∑ m ∈ s, f m) = ∑ m ∈ s, ℓ.foldr (fun i P => pderiv i P) (f m) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ih, map_sum]

def w518971 {σ F : Type} [Field F] (γ : Type) {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) :
    MvPolynomial ((γ ⊕ H₀.support) ⊕ σ) ℤ :=
  ∑ m : H₀.support, X (Sum.inl (Sum.inr m)) *
    rename (Sum.inr ∘ Subtype.val) (monomial (w688669 ℓ m.1).1 ((w688669 ℓ m.1).2 : ℤ))

lemma w131295 {σ F γ : Type} [Field F] {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) (c : γ → F) :
    aeval (Sum.elim (fun k => C (Sum.elim c (fun m : H₀.support => H₀.coeff m.1) k)) X) (w518971 γ H₀ ℓ) =
      (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀) : MvPolynomial σ F) := by
  conv_rhs => rw [as_sum H₀, w962035, map_sum, ← Finset.sum_coe_sort H₀.support]
  unfold w518971
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w749996, map_mul, aeval_X, aeval_rename]
  simp [monomial_eq, mul_assoc]

lemma w988879 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {m : T →₀ ℕ}
    (hm : m ∈ H₀.support) (i : T) : m i ≤ H₀.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  have := w039140 (Finsupp.single_le_iff.2 le_rfl : Finsupp.single i (m i) ≤ m)
  simpa [Finsupp.sum_single_index] using this

lemma w797177 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ}
    (w795580 : H₀.totalDegree ≤ g) (hT : T.card ≤ g) : H₀.support.card ≤ (g + 1) ^ g := by
  classical
  calc H₀.support.card ≤ (Fintype.piFinset fun _ : T => Finset.range (g + 1)).card :=
        Finset.card_le_card_of_injOn (fun d : T →₀ ℕ => (d : T → ℕ))
          (fun d hd => Fintype.mem_piFinset.2 fun i =>
            Finset.mem_range.2 (Nat.lt_succ_of_le ((w988879 hd i).trans w795580)))
          (fun d _ e _ h => DFunLike.coe_injective h)
    _ = (g + 1) ^ T.card := by simp [Fintype.card_piFinset]
    _ ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hT

lemma w144915 {σ F γ : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ} (ℓ : List T)
    (w795580 : H₀.totalDegree ≤ g) (hT : T.card ≤ g) (hℓ : ℓ.length ≤ g) :
    (w518971 γ H₀ ℓ).totalDegree ≤ g + 1 ∧ w661807 (w518971 γ H₀ ℓ) ≤ (g + 1) ^ g * (g + 1) ^ g := by
  unfold w518971
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
    exact (w039140 (w126600 ℓ m.1)).trans ((le_totalDegree m.2).trans w795580)
  · refine (w396325 _ _).trans ?_
    calc _ ≤ ∑ _m : H₀.support, (g + 1) ^ g := Finset.sum_le_sum fun m _ => by
          rw [rename_monomial, ← pow_one (X _), ← monomial_single_add]
          refine (w979642 _ _).trans ?_
          rw [Int.natAbs_natCast]
          exact (w175023 ℓ fun i => (w988879 m.2 i).trans w795580).trans
            (Nat.pow_le_pow_right (Nat.succ_pos g) hℓ)
      _ = H₀.support.card * (g + 1) ^ g := by simp
      _ ≤ (g + 1) ^ g * (g + 1) ^ g := Nat.mul_le_mul_right _ (w797177 w795580 hT)

def w350505 {σ : Type} [DecidableEq σ] (S : v750023 σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) : v750023 σ where
  γ := S.γ ⊕ M
  U := S.U.disjSum Finset.univ
  H := Sum.elim (fun k => rename Sum.inl (S.H k)) 0
  T := S.T.erase j
  R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j P

lemma w153536 {σ F : Type} [Field F] [DecidableEq σ] (S : v750023 σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) (c : S.γ → F) (b : M → F) (h : w991101 S.U S.H c) :
    w991101 (w350505 S M j P).U (w350505 S M j P).H (Sum.elim c b : (w350505 S M j P).γ → F) := by
  have hr : ∀ m : M, (Sum.inr m : S.γ ⊕ M) ∈ S.U.disjSum Finset.univ :=
    fun m => Finset.inr_mem_disjSum.2 (Finset.mem_univ m)
  refine ⟨fun i hi => ?_, fun v w573381 hsum => ?_⟩
  · cases i with
    | inl k =>
      have hk : k ∉ S.U := fun hk => hi (Finset.inl_mem_disjSum.2 hk)
      show aeval (Sum.elim c b) (rename Sum.inl (S.H k)) = 0
      rw [aeval_rename, Sum.elim_comp_inl]
      exact h.1 k hk
    | inr m => exact absurd (hr m) hi
  · have hw : (fun k => v (Sum.inl k)) = 0 := h.2 _ (fun l hl => w573381 _ (Finset.inl_mem_disjSum.2 hl)) fun k hk => by
      have : ∑ l : S.γ ⊕ M, v l * aeval (Sum.elim c b) (pderiv l (rename Sum.inl (S.H k))) = 0 :=
        hsum (Sum.inl k) fun hk' => hk (Finset.inl_mem_disjSum.1 hk')
      rw [Fintype.sum_sum_type] at this
      simpa [w350505, pderiv_rename Sum.inl_injective, aeval_rename, w573381 _ (hr _)] using this
    funext l
    cases l with
    | inl k => exact congr_fun hw k
    | inr m => exact w573381 _ (hr m)

end w878939

open w878939 in
theorem w567132 : w878939 := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS w552858 r ⟨H₀, w004413, w795580, w774704, w579418⟩
  classical
  have hT : S.T.card ≤ g := (Finset.card_le_univ S.T).trans hσ
  obtain ⟨ℓ, j, hℓ, hE⟩ := cut σ F F S.T (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) t H₀ w552858.2
    (by simpa [MvPolynomial.map_id] using w004413) w579418
  have w390252 : ℓ.length ≤ g := hℓ.trans w795580
  obtain ⟨w308868, w398051⟩ := w144915 (γ := S.γ) ℓ w795580 hT w390252
  have w048693 := hG.1
  have h₀ : g ≤ G^[2] g := w048693.w016201 2 g
  have h₁ : 1 ≤ G^[2] g := le_trans (by norm_num) (w048693.w397981 g)
  have hs : g + 1 ≤ G^[3] g := w048693.v707039 h₀ h₁
  have hp : (g + 1) ^ g ≤ G^[4] g := w048693.v049081 hs (w048693.up h₀ (by norm_num))
  have hq : (g + 1) ^ g * (g + 1) ^ g ≤ G' g := hG.le (w048693.v904578 hp hp) (by norm_num)
  have hc : g + (g + 1) ^ g ≤ G' g := hG.le (w048693.v707039 (w048693.up h₀ (by norm_num)) hp) (by norm_num)
  have hd : g + 1 ≤ G' g := hG.le hs (by norm_num)
  have hg : g ≤ G' g := hG.le h₀ (by norm_num)
  have hQ : v992012 (G' g) (w518971 S.γ H₀ ℓ) :=
    ⟨w308868.trans hd, w398051.trans (hq.trans (Nat.lt_two_pow_self).le)⟩
  refine ⟨w350505 S H₀.support j (w518971 S.γ H₀ ℓ), Sum.elim c fun m => H₀.coeff m.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, Finset.card_erase_lt_of_mem j.2⟩
  · show Fintype.card (S.γ ⊕ H₀.support) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_coe]
    exact le_trans (Nat.add_le_add hS.1 (w797177 w795580 hT)) hc
  · intro k
    cases k with
    | inl k => exact w586498 hg (w903527 Sum.inl_injective (hS.2.1 k))
    | inr m => exact w231464 _
  · intro i
    by_cases hi : i = j
    · subst hi
      simpa [w350505] using hQ
    · simpa [w350505, Function.update_of_ne hi] using
        w586498 hg (w903527 (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (hS.2.2 i))
  · exact w153536 S H₀.support j _ c _ w552858.1
  · have key : (fun i => aeval (Sum.elim (fun k => C ((Sum.elim c fun m : H₀.support => H₀.coeff m.1) k)) X)
          ((w350505 S H₀.support j (w518971 S.γ H₀ ℓ)).R i) : σ → MvPolynomial σ F) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) (↑j)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simpa [w350505] using w131295 H₀ ℓ c
      · simp only [w350505, Function.update_of_ne hi, aeval_rename]
        congr 2
        funext x
        cases x <;> rfl
    rw [← key] at hE
    exact hE
  · intro k
    cases k with
    | inl k => exact Or.inl ⟨k, rfl⟩
    | inr m => exact Or.inr (w774704 m.1)

end w439130.v262029.w374723.Core
