import P.M27866
import P.M95851
import P.M05305
import P.M69275
import P.M48180
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.v191352
theorem w929359 {a x : ℕ} (k : ℕ) (hk : 2 ≤ k) (h : a ≤ 65536 * ((x + 65536) * (x + 65536))) : a ≤ Q.T k x :=
  h.trans (Q.w560616 2 0 (Q.Le.mul .v952775 ((Q.Le.v570375 (Q.w765902 0 _)).mul (.v570375 (Q.w765902 0 _)))))
end w456828.v191352

namespace w901613.K.v191352
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
noncomputable section

def w824916 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)), 2 ≤ T → w943908 S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι w687479)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (z : ι → Ω), Top S z → w001567 w687479 z ∈ Ps) ∧ ∀ a : ι → w687479, w662836 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ w001567 w687479 z ≤ w001567 w687479 a
def w409426 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι w687479), 2 ≤ T → w943908 S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ v658437 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ w687479, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def w847895 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω), 2 ≤ T → w943908 S T → Top S z → ∃ r : MvPolynomial ι w687479, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → w687479, w662836 S a → eval a r ≠ 0 → w001567 w687479 z ≤ w001567 w687479 a
def w887177 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι w687479), 2 ≤ T → w943908 S T → Top S z →
  (∀ i, w851393 w687479 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ w687479, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, w357067 w687479 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      w357067 w687479 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def w281349 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  w943908 S T → v658437 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, w851393 w687479 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def w594085 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (w260135 N)), 2 ≤ T → w943908 S T → ∃ q q' : w047994 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → w687479, w662836 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), v658437 ξ ∧ v658437 η ∧
      w662836 S (Sum.elim ξ η) ∧ w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b)
def w508287 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (w260135 N)) (Φ : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField w687479 Ω), 2 ≤ T → w943908 S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (v089970 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, w851393 w687479 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin w687479 (Set.range (v089970 Φ η))) → (∃ l, ¬ w851393 w687479 ξ (v089970 Φ η l)) → Φ.d ≤ T ^ c
def w740494 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  w943908 S T → Top S (Sum.elim ξ η) → v658437 ξ → (∀ l, w851393 w687479 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank w687479 (w720778 w687479 ξ η p a) ∧
      finrank w687479 (w720778 w687479 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def w853687 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

section
open MvPolynomial Module Set
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open IntermediateField (adjoin)
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem w526063 : w847895 (fun x => 2 * x + 2 * x) := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, w624511, w886459⟩ := w034299 (v013735.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := w955610.D.v779970 hQ.1.1
    rw [← w955610.w803503.w879837 (IsScalarTower.toAlgHom w687479 Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact v036057 hT hS (v013735.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt w780236.2 w624511,
    fun a ha h => w886459 _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt w780236.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (w052834 hT hS s s1)⟩
theorem w374933 : w409426 (fun x => 2 * x) := fun ι κ _ _ => ⟨2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, w630743, w367541⟩ := v059528 (k := w687479) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (w630743.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, w674330, w399631⟩ := v059528 (k := w687479) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (w390991.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((w390991.1 w630743).trans (w768924 fun a => w179986
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, w080042⟩ := w869395 (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz w674330 fun i => by simpa using w399631 (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have w379032 : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) w687479,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (w367541 l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f w379032 fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((w992408 ((w080042 (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ w379032
        (e.trans (map_zero _).symm))) a).trans_eq (w148471 _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (v049081 hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (w080042 _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩
theorem w286320 : w824916 (fun x => 2 * x) := fun ι _ => ⟨2 * Fintype.card ι, le_rfl, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, w052834 hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (v013735.1 hz), fun a ha => by
      haveI : (w001567 w687479 a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := w001567 w687479 a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := w955610.D.v779970 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, v013735.2 hQ, le⟩⟩⟩
theorem w476249 : w887177 (fun x => 2 * (2 * (x + 1))) := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), le_rfl, fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 w080042 using fun o : Option ι => w876982 hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (v049081 hT _))
  have h : ∀ o : Option ι, w357067 w687479 (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((w578012 _ le_rfl).mul (w080042 o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem w157897 : w281349 (fun N => N + N) := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), (by simp), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (v939934 (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨w179986 ξ, h.2⟩⟩⟩
theorem w393259 : w594085 (fun N => 4 * (N + N)) := fun N => by
  obtain ⟨c, hcb, hc⟩ := w374933 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : w047994 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : w047994 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := w955610.D.v779970 hQ.1.1
      simp only [w780236, aeval_rename]
      by_cases i : v658437 (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (v013735.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q w087246 w105579 w358612 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => w087246 Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => w105579 Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => w358612 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (w052834 hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, w087246, w105579, w358612⟩ := key .inl
  obtain ⟨q', w255098, w344523, w837314⟩ := key .inr
  refine ⟨q, q', w087246, w255098, w105579, w344523, fun a b h ha hb => ?_⟩
  haveI : (w001567 w687479 (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := w001567 w687479 (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := w955610.D.v779970 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => w358612 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => w837314 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := w780236.1 (le m)
    rwa [aeval_rename] at this
  · rwa [w780236, aeval_rename]
  · have := w780236.1 (le m)
    rwa [aeval_rename] at this
  · rwa [w780236, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(v013735.2 hQ).1, le⟩
end

section
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra w687479 Ω]
theorem w506034 : w508287 (fun N => (2 * (2 * (N + N + 1)) + 1) * (N + N)) := fun N => by
  classical
  obtain ⟨c, hcb, int⟩ := w476249 (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; exact Nat.mul_le_mul_right _ (by omega)), fun T S Φ Ω _ _ _ ξ η E h d n t m al w470490 ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.v987712 (v080706 η) i = v080706 (v089970 Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have w646542 : range (v089970 Φ η) ⊆ v510590 (range η) := range_subset_iff.2 fun l => w365601
    (w161922 (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize v089970 Φ η = ζ at t w470490 h₀ fr w646542
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ v510590 (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (w571802.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ v510590 (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (w509514 _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ v510590 (E ∪ ζ '' A) := not_forall.1 fun k => hl (w346901 (union_subset
    (fun x hx => w885135 subset_union_left (w571802.2 (al x hx))) (subset_union_right.trans (w509514 _)))
      (w346901 (range_subset_iff.2 k) (w646542 (mem_range_self l))))
  have hx : Transcendental (adjoin w687479 (E ∪ ζ '' A)) (η s) := fun k =>
    hs (w571802.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have w597002 : E ≤ adjoin w687479 (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ v510590 (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin w687479 (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (w509514 _)) (h1.trans (w885135 (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (w597002 (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin w687479 (E ∪ ζ '' A) = κ at hx w597002 e2
  obtain ⟨r, -, r2, w080042, w773159⟩ := int T S Ω _ e 1 h d t (fun i => w571802.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have w109557 : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := w181628 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at w109557 D1 D2
  haveI : IsScalarTower w687479 (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := w862551 w109557 (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => w571802.1 (w346901 (range_subset_iff.2 fun a => w571802.2 (IsAlgebraic.of_pow w109557 (w571802.1
      (w509514 _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (w766487 (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over w687479 O := fun a => hO (algebraMap w687479 κ a)
    have v1 : max 1 (w874281 O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine w898346 Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (v080706 ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [v080706] using w773159 O o
    · exact w080042 (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have w646542 : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars w687479 := fun i => (IntermediateField.mem_restrictScalars w687479).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at w646542
    have w330046 : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars w687479 := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, w597002 hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => w646542 (.inr a))) (w470490 i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField w687479 Ω)
        (div_mem (w407519 (fun a => w646542 (e a)) r) (by rw [den, ← w079632]; exact w407519 w330046 _)) (pow_mem (w330046 s) _))) hx
theorem w350088 : w740494 (fun N => 2 * (2 * (N + N + 1)) + (N + N)) := fun N => by
  obtain ⟨c, hcb, int⟩ := w476249 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S Ω' _ _ w005195 η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[w687479] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank w687479 (w720778 w687479 w005195 η' p q) = finrank w687479 (w720778 w687479 (φ ∘ w005195) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule w687479 Ω => finrank w687479 U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [v713420, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, w851393 w687479 (φ ∘ w005195) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ w005195 = ξ at t i al
  generalize φ ∘ η' = η at t al
  have w741901 : ∀ s, w851393 w687479 ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [w179986 ξ l, al l]
  obtain ⟨r, r1, r2, w080042, -⟩ := int T S Ω _ Sum.inl 1 h d t w741901 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := w862551 (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact w741901) (adjoin w687479 (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin w687479 (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (v153280 ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := w896221 (η := η) i r1 r2 (fun l => w080042 (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (w181628 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := w019502 h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (w181628 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith
end
end
end w901613.K.v191352

namespace w901613.X.v191352
open MvPolynomial Module Finset
open NumberField Height w901613.K
variable {K : Type} [Field K] {N s : ℕ}
noncomputable section
theorem w725745 : w901613.K.v191352.w853687 (fun N => 3 * (N + 1)) := fun N => ⟨3 * (N + 1), le_rfl, fun K _ _ s F hs h1 h2 m G hm hG => w626225 ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [w841755, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩
end
end w901613.X.v191352

namespace w901613.K.v191352
open w901613.X.v191352
theorem w311688 : w744897 := fun ι _ =>
  (w526063 ι).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w409968 : w387708 := fun ι κ _ _ =>
  (w374933 ι κ).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w834115 : w445496 := fun ι _ =>
  (w286320 ι).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w230690 : w460285 := fun ι κ _ _ =>
  (w476249 ι κ).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w850911 : w928044 := fun N =>
  (w157897 N).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w494220 : w032255 := fun N =>
  (w393259 N).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w285106 : w455825 := fun N =>
  (w506034 N).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w567432 : w230396 := fun N =>
  (w350088 N).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem w651692 : w463976 := fun N =>
  (w725745 N).imp fun c h => ⟨h.1.trans (w456828.v191352.w929359 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
end w901613.K.v191352
