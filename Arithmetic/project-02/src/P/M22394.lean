import P.M41219

noncomputable section

namespace w439130.w824234.w906534

open MvPolynomial V.w052580 V.w618655

def w681076 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w957814 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    w681076 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem w603815 {τ : Type} (P Q : MvPolynomial τ ℤ) : w681076 (P + Q) ≤ w681076 P + w681076 Q := by
  classical
  have h1 := w957814 P (Finset.subset_union_left (s₂ := Q.support))
  have h2 := w957814 Q (Finset.subset_union_right (s₁ := P.support))
  rw [w957814 (P + Q) support_add, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
    exact Int.natAbs_add_le _ _

theorem w981166 {τ : Type} (P : MvPolynomial τ ℤ) : w681076 (-P) = w681076 P := by
  simp [w681076]

theorem w608056 {τ : Type} (d : τ →₀ ℕ) : w681076 (monomial d (1 : ℤ)) = 1 := by
  classical
  simp [w681076, support_monomial]

theorem w047776 {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) (H : MvPolynomial τ ℤ) :
    w681076 (rename f H) = w681076 H := by
  classical
  unfold w681076
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain f hf]

theorem w074230 {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (w573381 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (L : List ℕ) : (L.map v).prod = 0 ∨
      ∃ d : τ →₀ ℕ, (L.map v).prod = monomial d 1 ∧ (d.sum fun _ e => e) = L.length := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp, by simp⟩
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases w573381 i with h | ⟨t, ht⟩
    · exact Or.inl (by simp [h])
    rcases ih with h | ⟨d, hd, w795580⟩
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨Finsupp.single t 1 + d, by rw [ht, hd, X, monomial_mul_monomial, one_mul], ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), w795580, Finsupp.sum_single_index rfl,
      List.length_cons]
    omega

theorem w225877 {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (w573381 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (b : Bool) (L : List ℕ) :
    ((if b then -1 else 1) * (L.map v).prod).totalDegree ≤ L.length ∧
      w681076 ((if b then -1 else 1) * (L.map v).prod) ≤ 1 := by
  have w997474 : ∀ q : MvPolynomial τ ℤ, (if b then -1 else 1) * q = if b then -q else q := fun q => by
    cases b <;> simp
  rw [w997474]
  rcases w074230 v w573381 L with h | ⟨d, hd, w795580⟩
  · rw [h]; cases b <;> simp [w681076]
  · rw [hd]
    have h1 : (monomial d (1 : ℤ)).totalDegree ≤ L.length := by
      rw [totalDegree_monomial d one_ne_zero, w795580]
    cases b
    · exact ⟨h1, (w608056 d).le⟩
    · simp only [ite_true]
      rw [totalDegree_neg, w981166]
      exact ⟨h1, (w608056 d).le⟩

theorem w702040 {τ : Type} (c : v107705) (v : ℕ → MvPolynomial τ ℤ) (w573381 : ∀ i, v i = 0 ∨ ∃ t, v i = X t) :
    v992012 (w824234.size c) (c.val v) := by
  have key : ∀ c : v107705, (c.val v).totalDegree ≤ w824234.size c ∧ w681076 (c.val v) ≤ w824234.size c := by
    intro c
    induction c with
    | nil => simp [v107705.val, w824234.size, w681076]
    | cons m c ih =>
      have hv' : v107705.val v (m :: c) = (if m.1 then -1 else 1) * (m.2.map v).prod + v107705.val v c := by
        simp [v107705.val]
      have hs : w824234.size (m :: c) = m.2.length + 1 + w824234.size c := by
        simp [w824234.size]
      obtain ⟨t1, t2⟩ := w225877 v w573381 m.1 m.2
      rw [hv', hs]
      refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), (w603815 _ _).trans (by omega)⟩
  exact ⟨(key c).1, (key c).2.trans (Nat.lt_two_pow_self).le⟩

theorem v433469 (hC : w173926) (hE : w200664) : ∃ l : ℕ → List v107705, Computable l ∧
    ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, v992012 s H → ∃ c ∈ l s, c.val X = rename Fin.val H := by
  obtain ⟨t1, w038255, w833424⟩ := hE.w592268 (β := ℕ)
  obtain ⟨t2, w342257, w578171⟩ := hE.w592268 (β := Bool × List ℕ)
  refine ⟨fun s => (List.range (2 ^ s + 1)).flatMap fun k => t2 ([false, true].flatMap fun b =>
    ((List.range (s + 1)).flatMap fun k => t1 (List.range s, k)).map fun w => (b, w), k), by fun_prop, ?_⟩
  intro s n hn H hH
  obtain ⟨r, hr, hlen, hsupp⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val H)
  refine ⟨r, ?_, hr⟩
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r.length, ?_, (w578171 _ _ _).2 ⟨rfl, fun m hm => ?_⟩⟩
  · rw [hlen]
    have := w047776 Fin.val_injective H
    unfold w681076 at this
    rw [this]
    exact Nat.lt_succ_of_le hH.2
  · obtain ⟨b, w⟩ := m
    have hm' := hsupp _ hm
    have w014106 : w.length ≤ s := by
      have h1 := le_totalDegree hm'
      rw [show ((Multiset.toFinsupp (w : Multiset ℕ)).sum fun _ e => e) = w.length from
        Multiset.toFinsupp_sum_eq _] at h1
      exact h1.trans ((totalDegree_rename_le _ _).trans hH.1)
    have hw : ∀ i ∈ w, i < s := by
      classical
      intro i hi
      have hiv : i ∈ (rename Fin.val H).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hm', by rw [Multiset.toFinsupp_support]; simpa using hi⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename Fin.val H hiv)
      exact j.isLt.trans_le hn
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range]
    exact ⟨b, by cases b <;> simp, w, ⟨w.length, Nat.lt_succ_of_le w014106,
      (w833424 _ _ _).2 ⟨rfl, fun i hi => List.mem_range.2 (hw i hi)⟩⟩, rfl⟩

end w439130.w824234.w906534
