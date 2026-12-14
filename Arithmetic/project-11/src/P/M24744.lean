import P.M04338
import P.M52578

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial w439130.V.w618655
open Fintype (card)

section Size
variable {ι : Type}

private def w661807 (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w787286 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : w661807 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial ι ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w787286 support_add,
    w787286 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    w787286 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w396325 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (by omega)

private theorem w502933 (a : ι →₀ ℕ) (c : ℤ) : w661807 (monomial a c) ≤ c.natAbs := by
  classical
  rw [w787286 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem w366653 (P Q : MvPolynomial ι ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (w396325 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (w396325 _ _).trans
    (Finset.sum_le_sum fun b _ => (w502933 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [w661807, w661807, Finset.sum_mul_sum]

private theorem w586498 {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 a P) (h : a ≤ b) :
    v992012 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w231464 (a : ℕ) : v992012 a (0 : MvPolynomial ι ℤ) := by
  simp [v992012]

private theorem w191211 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    v992012 a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (w502933 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem w002415 : v992012 0 (1 : MvPolynomial ι ℤ) := by
  simpa using w191211 (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem w721313 (i : ι) : v992012 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := w502933 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem w480969 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 a P) : v992012 a (-P) := by
  simpa [v992012, support_neg, totalDegree_neg] using hP

private theorem w248387 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : v992012 a P)
    (hQ : v992012 b Q) : v992012 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w366653 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w266155 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 a P) (k : ℕ) :
    v992012 (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using w002415
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w248387 ih hP

private theorem w524220 {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, v992012 (b i) (f i)) : v992012 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w002415
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact w248387 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem w418337 {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, v992012 a (f i)) (hs : s.card ≤ 2 ^ c) : v992012 (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := w396325 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem w903527 {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : v992012 a P) : v992012 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem w797177 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem w775949 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section w410055
variable {ι : Type}

private theorem w069882 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : w596923 a q) (h : a ≤ b) : w596923 b q :=
  ⟨hq.1.trans h, fun k => w586498 (hq.2 k) h⟩

private theorem w599319 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 a P) :
    w596923 a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, w231464 _]

private theorem w463627 {a : ℕ} (h : 1 ≤ a) :
    w596923 a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [w586498 w002415 (Nat.zero_le _), w231464 _]

private theorem w186369 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : w596923 a q) (j : ℕ) : w596923 (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine w248387 (w191211 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact w231464 _

private theorem w901117 {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem w810655 {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem w214171 {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [w901117]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := w810655 hs.1
  omega

private theorem w685387 {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : v992012 g τ)
    (hc : ∀ j, v992012 b (c j)) (hw : v992012 e w) :
    v992012 (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (w214171 τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact w901117 τ c k
  refine w418337 _ (fun k _ => w248387 ?_ (w586498 (w266155 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine w418337 _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (w797177 hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine w248387 (w191211 (w775949 hτ hs')) (w586498
    (w524220 _ fun j _ => w266155 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((w810655 hs').trans hτ.1)

end w410055

section Cover
variable {γ σ ν ζ φ : Type}

private theorem w342066 :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem w153311 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : v992012 a P) :
    v992012 a (w494645.w777494 γ σ ν P) :=
  w903527 w342066 hP

private theorem w064352 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : w596923 a q) : v992012 (3 * a) (w494645.w069939 q) := by
  rw [w494645.w069939, q.as_sum_range' (a + 1)
      (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine w586498 (w418337 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact w586498 (w248387 (w153311 (hq.2 k)) (w266155 (w721313 _) k)) (by omega)

variable [Fintype φ] [DecidableEq φ]

private theorem w332144 (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : w003258.w080016 g 𝒜) (hτ : v992012 g τ) :
        w003258.w080016 (40 * (g + 1) ^ 3)
            (w494645.w342238 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), w596923 g q →
      ∀ j, v992012 (6 * g) (w494645.w069939 (Polynomial.hasseDeriv j q)) :=
    fun q hq j => w586498 (w064352 (w186369 hq j)) (by omega)
  have hd : v992012 (6 * g) (w494645.w545395 𝒜) := by
    rw [w494645.w545395, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have w133151 : v992012 (6 * g) (w494645.w069939 𝒜.W) := w586498 (w064352 hW)
      (by omega)
  have w462571 : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, v992012 (6 * g) P → k ≤ g →
      v992012 (6 * g * g) (P ^ k) := fun hP hk =>
    w586498 (w266155 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, v992012 (6 * g + 6 * g * g) (w494645.w482777 𝒜 j) := fun j => by
    have h1 : v992012 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      w586498 (w266155 (w480969 w002415) _) (by simp)
    unfold w494645.w482777
    exact w586498 (w248387 (w248387 h1 (hH _ hW _)) (w462571 w133151 (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      v992012 (12 * g * (g + 1)) (w494645.w482777 𝒜 j * w494645.w545395 𝒜 ^ (j
          : ℕ)) := fun j =>
    w586498 (w248387 (hnum j) (w462571 hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : v992012 (6 * g * g) (w494645.w545395 𝒜 ^ 𝒜.W.natDegree) := w462571 hd hN
  have w240723 : v992012 (18 * (g + 1) ^ 3) (w494645.w209532 𝒜 τ) := by
    rw [w494645.w209532]
    exact w586498 (w685387 rfl hτ hc hw) (by nlinarith)
  have hm : (w494645.w015545 𝒜 τ).natDegree ≤ g :=
    (w214171 τ
        fun j => w494645.w482777 𝒜 j * w494645.w545395 𝒜 ^ (j : ℕ)).trans hτ.1
  have w728137 : ∀ s : Finset φ, v992012 (6 * g * g) (∏ f ∈ s, w494645.w069939 (𝒜.β f)) :=
      fun s => by
    refine w586498 (w524220 s fun f _ => w064352 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have w528517 : v992012 (6 * g * g) (w494645.w507593 𝒜) := w728137 _
  have hK : w494645.w856946 𝒜 M ≤ 2 * g + 1 :=
      by unfold w494645.w856946; omega
  have w041014 : ∀ k ≤ w494645.w856946 𝒜 M, v992012 (6 * g * (2 * g + 1))
      (w494645.w545395 𝒜 ^ k) := fun k hk =>
    w586498 (w266155 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have w793388 : v992012 g (w494645.w777494 γ σ ν 𝒜.D) := w153311 hD
  refine ⟨?_, w463627 (by nlinarith), fun f w => w599319 ?_, fun f => w599319 ?_⟩
  · exact w586498 (w248387 (w248387 (w248387 w793388 (w041014 _ le_rfl)) w528517) w240723)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [w494645.w100051]
    · exact w586498 (w248387 (w248387 (w248387 (w248387 w793388
        (w041014 _ (Nat.sub_le _ _))) w528517) w240723) (hnum j)) (by nlinarith)
    · exact w586498 (w248387 (w248387 (w248387 (w248387 (w248387 w793388
        (w041014 _ (Nat.sub_le _ _))) (w728137 _)) w240723) (hH _ (hβ f) j))
        (w462571 (w480969 w133151) (by have := j.isLt; omega))) (by nlinarith)
    · exact w586498 (w248387 (w248387 (w248387 (w248387
        (w041014 _ (Nat.sub_le _ _)) w528517) w240723) (hH _ (hz f i) j))
        (w462571 (w480969 w133151) (by have := j.isLt; omega))) (by nlinarith)
    · exact w586498 (w248387 (w248387 (w248387 w793388 (w041014 _ le_rfl)) w528517)
        (w266155 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact w586498 (w248387 (w248387 (w248387 (w041014 _ le_rfl) w528517) w240723)
      (w064352 (hβ f))) (by nlinarith)

end Cover

private theorem w020095 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have w759487 : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have w004267 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le w759487 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := w004267
    _ ≤ G' g := h.2 g

theorem w627152.w169941 : w426908 w003258.w923546 := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  classical
  obtain ⟨hD, hW, hz, hβ⟩ := w332144 𝒜 M τ (by omega) h𝒜 hτ
  have hE := w020095 hG g
  exact ⟨w494645.w342238 𝒜 M τ, ⟨w586498 hD hE, w069882 hW hE,
    fun f i => w069882 (hz f i) hE, fun f => w069882 (hβ f) hE⟩,
    w494645.w034348 𝒜 M τ⟩

end w403962.w820376.w057328
