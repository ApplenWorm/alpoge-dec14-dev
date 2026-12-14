module
public import P.M77812
public import P.M86387

@[expose] public section

noncomputable section
namespace w439130.w364882.Order
open MvPolynomial w439130.V.w618655

variable (E : w198150)

theorem w461551 {m : ℕ} (f : Fin m → E.K) {x : E.K} :
    x ∈ Submodule.span (w978860 E.y) (Set.range f) ↔
      ∃ a : Fin m → E.K, (∀ k, a k ∈ w978860 E.y) ∧ x = ∑ k, a k * f k := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

theorem w917309 (hTR : w804803) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (w978860 E.y) (Set.range z))
    (w811480 : ∀ l, z l ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (w978860 E.y) x →
      aeval E.y D * x ∈ O) (a : Fin g → E.K) (ha : ∀ k, a k ∈ w978860 E.y) :
    (∃ n : ℕ, ∃ u ∈ O, (∑ k, a k * z k) ^ n = aeval E.y D * u) ↔
      ∀ l i, ∃ c ∈ w978860 E.y,
        (∑ k, a k * w960078 E θ (z k * z l)) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  have hx : ∑ k, a k * z k ∈ O := (w702140 hO).mpr ⟨a, ha, rfl⟩
  have w490566 : ∀ l, z l ∈ O := fun l => by
    rw [← SetLike.mem_coe, hO]; exact Submodule.subset_span ⟨l, rfl⟩
  have hxL : ∑ k, a k * z k ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K) :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _
      (⟨a k, w269882 (ha k)⟩ : gen E.y)) (w811480 k)
  have w592256 : ∀ l, w960078 E θ ((∑ k, a k * z k) * z l) = ∑ k, a k * w960078 E θ (z k * z l) := fun l => by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact w491228 E θ a _ (fun k => w269882 (ha k)) fun k => mul_mem (w811480 k) (w811480 l)
  rw [v684901 E hTR hθ hO w811480 hD0 hint hx]
  constructor
  · intro h l i
    obtain ⟨c, hc, he⟩ := h (z l) (w490566 l) i
    exact ⟨c, hc, by rw [← w592256]; exact he⟩
  · intro h w hw i
    obtain ⟨b, hb, rfl⟩ := (w702140 hO).mp hw
    choose c hc he using fun l => h l i
    refine ⟨∑ l, b l * c l, sum_mem fun l _ => mul_mem (hb l) (hc l), ?_⟩
    have hsum : w960078 E θ ((∑ k, a k * z k) * ∑ l, b l * z l) =
        ∑ l, b l * w960078 E θ ((∑ k, a k * z k) * z l) := by
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm _ (b _)]
      exact w491228 E θ b _ (fun l => w269882 (hb l)) fun l => mul_mem hxL (w811480 l)
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w592256, mul_assoc, he l]
    ring


section Span
variable {G : ℕ → ℕ}

open Classical in
def w536268 {g : ℕ} (t : Fin g → Fin g → E.K) (w396367 : E.τ → E.K) (d : E.K) :
    (Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ) → E.K :=
  fun q => Sum.elim (fun k => t k q.2.1 * w396367 q.2.2) (fun p => if p = q.2 then -d else 0) q.1

theorem w239861 {g : ℕ} (t : Fin g → Fin g → E.K) (w396367 : E.τ → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin g × E.τ) → E.K) (l : Fin g) (i : E.τ) :
    ∑ q, a q * w536268 E t w396367 d (q, (l, i)) = (∑ k, a (Sum.inl k) * t k l) * w396367 i - d * a (Sum.inr (l, i)) := by
  classical
  simp only [w536268, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]
  ring

theorem w522181 {m g : ℕ} (e : Fin m → E.K) (β : Fin m → Fin g → E.K) (t : Fin g → E.K) :
    ∑ k, (∑ r, e r * β r k) * t k = ∑ r, e r * ∑ k, β r k * t k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem w471005 (hTR : w804803) (hG : w767388 G) (hS : w991617 G) (hK : v983226 G) {g : ℕ}
    {z : Fin g → E.K} {D : MvPolynomial E.τ ℤ} {O : Subring E.K} (hz : E.w889322 g z) (hD : v992012 g D)
    (hD0 : D ≠ 0) (hO : (O : Set E.K) = Submodule.span (w978860 E.y) (Set.range z))
    (hint : ∀ x ∈ gen (Sum.elim E.y z), IsIntegral (w978860 E.y) x → aeval E.y D * x ∈ O) :
    ∃ j : Fin (G (G^[8] g)) → E.K, (∀ r, w854558 (G^[13] g) E.y (j r)) ∧
      ∀ x, (x ∈ O ∧ ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
        x ∈ Submodule.span (w978860 E.y) (Set.range j) := by
  classical
  have w571516 := hS.1.1
  have hR := hS.1.2.1
  have w830589 := hS.1.2.2.2.2.2.2.2.2.2.2.2
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (w702140 hO).mp O.one_mem
      simp at h1
    · exact h
  have w333658 := hz.2.2 ⟨0, hg⟩
  have w986095 : ∀ i, w854558 (G g) E.y (E.y i) := (w571516 E g _ _ w333658 w333658).2.2.2.2.1
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.w324033 hij le_rfl
  have hτ : Fintype.card E.τ ≤ g := hz.1
  have hy : ∀ n, 1 ≤ n → ∀ i, w854558 (G^[n] g) E.y (E.y i) := fun n hn i =>
    w968506 (w986095 i) (hle 1 n hn)
  have hzs : ∀ n l, w854558 (G^[n] g) E.y (z l) := fun n l => w968506 (hz.2.2 l) (hle 0 n (Nat.zero_le n))
  obtain ⟨θ, w875500, hθs, w242493, w638554, w445301⟩ := w830589 E (G g) E.τ (Fin g) E.y z
    ⟨hτ.trans (hle 0 1 (by norm_num)), hτ.trans (hle 0 1 (by norm_num)), w986095⟩
    ⟨hτ.trans (hle 0 1 (by norm_num)), (Fintype.card_fin g).le.trans (hle 0 1 (by norm_num)), hzs 1⟩
    fun l => w592472 E (hz.2.2 l)
  have hθ : IsIntegral (gen E.y) θ := w242493.isIntegral
  have w547329 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), x ∈ gen (Sum.elim E.y z) := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)).restrictScalars ℚ := hx
    rw [IntermediateField.adjoin_adjoin_left] at hx'
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx'
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inr l, rfl⟩) w875500
  have w642536 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (w978860 E.y) x →
      aeval E.y D * x ∈ O := fun x hx hxi => hint x (w547329 x hx) hxi
  have w256465 : ∀ k l, w854558 (G^[7] g) E.y (w960078 E θ (z k * z l)) := fun k l => by
    have h := w975137 E hG hS hθ (s := G^[2] g) (hg.trans_le (hle 0 2 (by norm_num)))
      (hτ.trans (hle 0 2 (by norm_num))) hθs w638554 (mul_mem (w445301 k) (w445301 l))
      (w968506 (w571516 E g _ _ (hz.2.2 k) (hz.2.2 l)).2.1 (hle 1 2 (by norm_num)))
    rwa [← Function.iterate_add_apply] at h
  have h2g : 2 * g ≤ G g := by rw [two_mul]; exact hG.v707039 (i := 0) le_rfl le_rfl
  have w223204 : ∀ i, w854558 (G^[2] g) E.y (aeval E.y (pderiv i D)) := fun i =>
    w722959 hR E w986095 (w586498 (w954167 hD i) h2g)
  have hd : w854558 (G^[2] g) E.y (aeval E.y D) :=
    w722959 hR E w986095 (w586498 hD (hle 0 1 (by norm_num)))
  have w592172 : w854558 (G^[7] g) E.y (aeval E.y D) := w968506 hd (hle 2 7 (by norm_num))
  have w376869 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have w568529 : Fintype.card (Fin g ⊕ (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.v904578 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.v707039 (hle 0 1 (by norm_num)) h1
    exact h2.trans (hle 2 8 (by norm_num))
  have w132578 : Fintype.card ((Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.v904578 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.v707039 (hle 0 1 (by norm_num)) h1
    have h3 : (g + g * Fintype.card E.τ) * (g * Fintype.card E.τ) ≤ G^[3] g :=
      hG.v904578 h2 (h1.trans (hle 1 2 (by norm_num)))
    exact h3.trans (hle 3 8 (by norm_num))
  have hfv : E.w889322 (G^[8] g) (w536268 E (fun k l => w960078 E θ (z k * z l))
      (fun i => aeval E.y (pderiv i D)) (aeval E.y D)) := by
    refine ⟨hτ.trans (hle 0 8 (by norm_num)), w132578, ?_⟩
    rintro ⟨k | p, l, i⟩
    · rw [← w376869]
      exact (w571516 E (G^[7] g) _ _ (w256465 k l) (w968506 (w223204 i) (hle 2 7 (by norm_num)))).2.1
    · simp only [w536268, Sum.elim_inr]
      rw [← w376869]
      split_ifs
      · exact (w571516 E (G^[7] g) _ _ w592172 w592172).2.2.1
      · simpa using (w571516 E (G^[7] g) _ _ w592172 w592172).2.2.2.2.2 0 (by simp)
  have hfy : E.w889322 (G^[8] g) E.y :=
    ⟨hτ.trans (hle 0 8 (by norm_num)), hτ.trans (hle 0 8 (by norm_num)), hy 8 (by norm_num)⟩
  obtain ⟨b, hb, w050337, w264725⟩ := w485986 hK E E.y _ hfy hfv w568529
  have hβ : ∀ r q, w854558 (G^[10] g) E.y (aeval E.y (b r q)) := fun r q => by
    have h := w722959 hR E (g := G^[9] g) (hy 9 (by norm_num))
      (by simpa [Function.iterate_succ_apply'] using hb r q)
    simpa [Function.iterate_succ_apply'] using h
  have hj : ∀ r, w854558 (G^[13] g) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have h := w634242 hR E (g := G^[11] g) (fun k => by
      have h' := (w571516 E (G^[10] g) _ _ (hβ r (Sum.inl k)) (hzs 10 k)).2.1
      simpa [Function.iterate_succ_apply'] using h') (hg.trans_le (hle 0 11 (by norm_num)))
    refine w968506 h ?_
    rw [Fintype.card_fin, show G^[13] g = G (G^[12] g) from Function.iterate_succ_apply' G 12 g]
    exact hG.1 (hG.v707039 le_rfl (hle 0 11 (by norm_num)))
  refine ⟨fun r => ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hj, fun x => ?_⟩
  rw [w461551]
  constructor
  · rintro ⟨w538510, w062432⟩
    obtain ⟨a, ha, rfl⟩ := (w702140 hO).mp w538510
    choose c hc hce using (w917309 E hTR hθ hO w445301 hD0 w642536 a ha).mp w062432
    obtain ⟨e, he, hae⟩ := w264725 (Sum.elim a fun p => c p.1 p.2) (by rintro (k | p) <;> simp [ha, hc])
      (by
        rintro ⟨l, i⟩
        rw [w239861]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hce l i]
        ring)
    refine ⟨e, he, ?_⟩
    rw [← w522181]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hae (Sum.inl k)
    simp only [Sum.elim_inl] at h
    rw [h]
  · rintro ⟨e, he, rfl⟩
    rw [← w522181]
    have ha : ∀ k, ∑ r, e r * aeval E.y (b r (Sum.inl k)) ∈ w978860 E.y := fun k =>
      sum_mem fun r _ => mul_mem (he r) (w034204 _)
    refine ⟨(w702140 hO).mpr ⟨_, ha, rfl⟩, (w917309 E hTR hθ hO w445301 hD0 w642536 _ ha).mpr
      fun l i => ⟨∑ r, e r * aeval E.y (b r (Sum.inr (l, i))),
        sum_mem fun r _ => mul_mem (he r) (w034204 _), ?_⟩⟩
    have hr : ∀ r, (∑ k, aeval E.y (b r (Sum.inl k)) * w960078 E θ (z k * z l)) * aeval E.y (pderiv i D) =
        aeval E.y D * aeval E.y (b r (Sum.inr (l, i))) := fun r => by
      have h := w050337 r (l, i)
      rw [w239861] at h
      linear_combination h
    rw [w522181, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hr r]
    ring

end Span

end w439130.w364882.Order
