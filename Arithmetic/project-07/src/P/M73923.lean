module
public import P.M77255
public import P.M96036

@[expose] public section

noncomputable section
namespace w387988.w233111
open NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750
open w387988.w233111.w164386

namespace w648032

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w721313 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : v992012 g (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hg, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

theorem w183514 {σ K : Type} [CommRing K] {e : ℕ} (he : 1 ≤ e) {t : σ → K}
    (h : ¬ w536890 e t) (i : σ) : t i ≠ 0 := fun h0 =>
  h ⟨X i, X_ne_zero i, w721313 he i, by simp [h0]⟩

theorem w211533 {σ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} (h : w536890 e t) (he : e ≤ e') :
    w536890 e' t :=
  h.elim fun H hH => ⟨H, hH.1, w586498 hH.2.1 he, hH.2.2⟩

theorem w681508 {σ ν K : Type} [Field K] {N N' : ℕ} {T : Set ((σ ⊕ ν → K) × (σ → σ ⊕ ν → K))} (h : v527894 N T)
    (hN : N' ≤ N) : v527894 N' T :=
  fun H hH w795580 => h H hH (w795580.trans hN)

theorem w964347 {Z K : Type} [Fintype Z] [Field K] (z : Z → K) :
    w991101 (Finset.univ : Finset Z) (0 : Z → MvPolynomial Z ℤ) z :=
  ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ w573381 _ => funext fun l => w573381 l (Finset.mem_univ l)⟩

def w996517 (G : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => g + 3 * (g + 1) * g
  | k + 1 => 2 ^ G (w996517 G g k) * G (w996517 G g k)

theorem w231428 {G : ℕ → ℕ} (hG : ∀ b, b < G b) (g : ℕ) : Monotone (w996517 G g) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show w996517 G g k ≤ 2 ^ G (w996517 G g k) * G (w996517 G g k)
  exact (hG _).le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

section Bounds
variable {G G' : ℕ → ℕ}

theorem w930803 (w727006 : w648276) (w513829 : v383889 1 G G') (g d : ℕ) :
    G^[99] (w996517 G g g + d) ≤ G' (g + d) := by
  obtain ⟨-, -, -, hmono, w382736, w004267, hrec, -⟩ := w727006 G w513829.1
  have w974735 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have w547274 : ∀ {b x : ℕ} (j : ℕ), x ≤ b → x ≤ G^[j] b := fun j hx =>
    hx.trans (hmono 0 j _ _ (Nat.zero_le j) le_rfl)
  refine (hrec (g + d) g (fun k => w996517 G g k + d) (w547274 97 (Nat.le_add_right g d)) ?_ ?_).trans (w513829.2 _)
  · show g + 3 * (g + 1) * g + d ≤ G^[99] (g + d)
    have hg : g ≤ G^[3] (g + d) := w547274 3 (Nat.le_add_right g d)
    have hd : d ≤ G^[3] (g + d) := w547274 3 (Nat.le_add_left d g)
    have h1 : 1 ≤ G^[3] (g + d) := le_trans (by norm_num) (w004267 (g + d))
    have h3 : 3 ≤ G^[3] (g + d) := le_trans (by norm_num) (w004267 (g + d))
    have hg1 : g + 1 ≤ G^[4] (g + d) := (w382736 3 _ _ _ hg h1).1
    have hm : 3 * (g + 1) ≤ G^[5] (g + d) := (w382736 4 _ _ _ (w974735 h3 (by norm_num)) hg1).2.1
    have hm' : 3 * (g + 1) * g ≤ G^[6] (g + d) := (w382736 5 _ _ _ hm (w974735 hg (by norm_num))).2.1
    have hs : g + 3 * (g + 1) * g ≤ G^[7] (g + d) := (w382736 6 _ _ _ (w974735 hg (by norm_num)) hm').1
    exact w974735 (w382736 7 _ _ _ hs (w974735 hd (by norm_num))).1 (by norm_num)
  · intro j _
    show 2 ^ G (w996517 G g j) * G (w996517 G g j) + d ≤ G^[99] (w996517 G g j + d)
    have hs : w996517 G g j ≤ G^[0] (w996517 G g j + d) := Nat.le_add_right _ d
    have w417284 := (w382736 0 _ _ _ hs hs).2.2.2.2.2
    have w688451 := (w382736 1 _ _ _ w417284 w417284).2.2.2.1
    have hp := (w382736 2 _ _ _ w688451 (w974735 w417284 (by norm_num))).2.1
    have hd : d ≤ G^[3] (w996517 G g j + d) := w547274 3 (Nat.le_add_left d _)
    exact w974735 (w382736 3 _ _ _ hp hd).1 (by norm_num)

theorem w409941 (w727006 : w648276) (w513829 : v383889 1 G G') {g k : ℕ} (hk : k ≤ g) (d : ℕ) :
    G (w996517 G g k + d) ≤ G' (g + d) := by
  obtain ⟨hlt, -, -, hmono, w382736, -⟩ := w727006 G w513829.1
  have hs : w996517 G g k + d ≤ G^[0] (w996517 G g g + d) := Nat.add_le_add_right (w231428 hlt g hk) d
  exact ((w382736 0 _ _ _ hs hs).2.2.2.2.2.trans (hmono 1 99 _ _ (by norm_num) le_rfl)).trans
    (w930803 w727006 w513829 g d)

theorem w353468 (w727006 : w648276) (w513829 : v383889 1 G G') {g k m : ℕ} (hk : k ≤ g)
    (hm : m ≤ w996517 G g k) :
    G (w996517 G g k) * (2 ^ (G (w996517 G g k) + 1) + 1) ^ (G (w996517 G g k) + 1) ^ m ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, w382736, w004267, -⟩ := w727006 G w513829.1
  have w974735 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have hy : w996517 G g k ≤ w996517 G g g := w231428 hlt g hk
  have he : G (w996517 G g k) ≤ G^[1] (w996517 G g g) := w513829.1.1 hy
  have h1 : 1 ≤ G^[3] (w996517 G g g) := le_trans (by norm_num) (w004267 _)
  have he1 := (w382736 3 _ _ _ (w974735 he (by norm_num)) h1).1
  have h2 := (w382736 4 _ _ _ he1 he1).2.2.2.1
  have h21 := (w382736 5 _ _ _ h2 (w974735 h1 (by norm_num))).1
  have hm' : m ≤ G^[6] (w996517 G g g) := (hm.trans hy).trans (hmono 0 6 _ _ (by norm_num) le_rfl)
  have w462571 := (w382736 6 _ _ _ (w974735 he1 (by norm_num)) hm').2.2.1
  have hpow2 := (w382736 7 _ _ _ (w974735 h21 (by norm_num)) w462571).2.2.1
  have w264725 := (w382736 8 _ _ _ (w974735 he (by norm_num)) hpow2).2.1
  exact (w264725.trans (hmono 9 99 _ _ (by norm_num) le_rfl)).trans (w930803 w727006 w513829 g 0)

end Bounds

theorem w445927 {G : ℕ → ℕ} (hnext : w890905) (hG : ∀ b, b < G b) {g : ℕ} {Z K : Type} [Fintype Z]
    [DecidableEq Z] [Field K] [CharZero K] (z : Z → K) (w512847 : Fintype.card Z ≤ g) :
    ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, v992012 (w996517 G g k) (H j)) ∧ w991101 U H z ∧
      ¬ w536890 (G (w996517 G g k)) fun j : U => z j := by
  have key : ∀ m k (U : Finset Z) (H : Z → MvPolynomial Z ℤ), U.card ≤ m → k + U.card ≤ g →
      (∀ j, v992012 (w996517 G g k) (H j)) → w991101 U H z →
      ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, v992012 (w996517 G g k) (H j)) ∧
        w991101 U H z ∧ ¬ w536890 (G (w996517 G g k)) fun j : U => z j := by
    intro m
    induction m with
    | zero =>
      intro k U H hU hk hH hE
      refine ⟨k, by omega, U, H, hH, hE, fun hx => ?_⟩
      obtain ⟨j, hj, -⟩ := hnext _ Z K U H z (fun j => w586498 (hH j) (hG _).le) hE hx
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    | succ m ih =>
      intro k U H hU hk hH hE
      by_cases hx : w536890 (G (w996517 G g k)) fun j : U => z j
      · obtain ⟨j, hj, H', w837062, w745764⟩ := hnext _ Z K U H z (fun j => w586498 (hH j) (hG _).le) hE hx
        have hcard := Finset.card_erase_of_mem hj
        have := Finset.card_pos.2 ⟨j, hj⟩
        exact ih (k + 1) (U.erase j) H' (by omega) (by omega) w837062 w745764
      · exact ⟨k, by omega, U, H, hH, hE, hx⟩
  exact key _ 0 Finset.univ 0 le_rfl (by simpa using w512847) (fun _ => ⟨by simp, by simp⟩) (w964347 z)

theorem w139008 (w727006 : w648276) (hnext : w890905) (hgen : w009798) (w462571 : w343511)
    {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g : ℕ) {Z σ ν : Type} [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (hcard : Fintype.card (Z ⊕ σ ⊕ ν) ≤ g)
    (hρ : ∀ i, v992012 g (ρ i)) {F : Type} [Field F] [NumberField F] (K : ℕ → ℝ) (err : ℝ)
    (hK : ∀ k ≤ g, K (w996517 G g k) ≤ 3 * (g + 1) * err)
    (hF : ∀ (n : ℕ) (σ' ν' : Type) [Fintype σ'] [DecidableEq σ'] [Fintype ν'] [DecidableEq ν']
      (ρ' : ν' → MvPolynomial (σ' ⊕ ν') ℤ), g ≤ n → Fintype.card (σ' ⊕ ν') ≤ n → (∀ i, v992012 n (ρ' i)) →
      ∀ (x : σ' ⊕ ν' → F) (v : σ' → σ' ⊕ ν' → F), v732650 ρ' x v → w536890 (G n) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ' → σ' ⊕ ν') (b : FinitePlace F → σ' → σ' ⊕ ν'),
          (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) →
          w449595 (w015344 x v) (fun I s => x (I s)) a b ≤ (1 / (n + 1) : ℝ) * ∑ l, logHeight₁ (x l) + K n)
    (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) (hT : ∀ p ∈ T, w768047 ρ z p.1 p.2)
    (hD : v527894 (G' g) T) :
    ∃ p ∈ T, w092658 z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) + err) := by
  classical
  have hlt := (w727006 G w513829.1).1
  have hc := hcard
  simp only [Fintype.card_sum] at hc
  have w512847 : Fintype.card Z ≤ g := by omega
  obtain ⟨k, hk, U, H, hH, hE, w301734⟩ := w445927 (G := G) hnext hlt z w512847
  have w143865 : g + 3 * (g + 1) * g ≤ w996517 G g k := w231428 hlt g (Nat.zero_le k)
  have hgn : g ≤ w996517 G g k := le_trans (Nat.le_add_right _ _) w143865
  have w453528 : ∀ j ∈ U, z j ≠ 0 := fun j hj =>
    w183514 (lt_of_le_of_lt (Nat.zero_le _) (hlt _)) w301734 ⟨j, hj⟩
  have w129980 : Fintype.card U ≤ Fintype.card Z := by simpa using Finset.card_le_univ U
  have hUc : Fintype.card U + Fintype.card {j // j ∉ U} = Fintype.card Z := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hσ : 3 * (g + 1) * Fintype.card σ ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  have w312890 : 3 * (g + 1) * (Fintype.card σ + Fintype.card ν) ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p, hpT, w911492⟩ := hgen (G (w996517 G g k)) (3 * (g + 1)) U σ ν F (fun j : U => z j) T w301734
    (w681508 hD (w353468 w727006 w513829 hk (by omega)))
  obtain ⟨R, V, hR, w674493, w758730⟩ := w462571 (w996517 G g k) (3 * (g + 1)) Z σ ν F ρ U H z (fun i => (p i).1)
    (fun i => (p i).2) (fun i => w586498 (hρ i) hgn) hH hE (fun i => hT _ (hpT i))
  have w585466 : Fintype.card ((U ⊕ Fin (3 * (g + 1)) × σ) ⊕ {j // j ∉ U} ⊕ Fin (3 * (g + 1)) × ν) ≤
      w996517 G g k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_add] at w312890
    omega
  rcases hF (w996517 G g k) _ _ R hgn w585466 hR _ V w674493 with hex | hbound
  · exact absurd hex w911492
  refine (w554708 (by omega : 0 < 3 * (g + 1)) z (fun i => (p i).1) (fun i => (p i).2)
    (fun i => (1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) + err) ?_).elim
    fun i hi => ⟨p i, hpT i, hi⟩
  intro a b ha hb
  have h1 := w214326 w453528 ?hX₁ ?hX₂ w758730 a b ha hb
  case hX₁ => exact fun _ _ => rfl
  case hX₂ => exact fun I q => by rcases h : I q.1 q.2 with s | m <;> simp [h]
  have h2 := hbound _ _ (fun w => w231406 w453528 w758730 fun i => ha i w)
    (fun w => w231406 w453528 w758730 fun i => hb i w)
  have h3 : ∑ l, logHeight₁ (Sum.elim (Sum.elim (fun j : U => z j) fun q : Fin (3 * (g + 1)) × σ =>
      (p q.1).1 (.inl q.2)) (Sum.elim (fun j : {j // j ∉ U} => z j) fun q : Fin (3 * (g + 1)) × ν =>
        (p q.1).1 (.inr q.2)) l) = ∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have hsplit : ∑ j : U, logHeight₁ (z j) + ∑ j : {j // j ∉ U}, logHeight₁ (z j) = ∑ j, logHeight₁ (z j) := by
      convert Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ U) fun j => logHeight₁ (z j)
    linarith
  rw [h3] at h2
  have hK' := hK k hk
  have hA : 0 ≤ ∑ j, logHeight₁ (z j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hB : 0 ≤ ∑ i, ∑ l, logHeight₁ ((p i).1 l) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have hng : (g : ℝ) + 1 ≤ w996517 G g k + 1 := by exact_mod_cast Nat.add_le_add_right hgn 1
  have w094685 : 1 / ((w996517 G g k : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := one_div_le_one_div_of_le hg0 hng
  have w423175 : 1 / ((w996517 G g k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (w996517 G g k) : (0 : ℝ) ≤ _)]
  have h4 : 1 / ((w996517 G g k : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l)) ≤
      ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_right w094685 hB, mul_le_mul_of_nonneg_right w423175 hA]
  have hsum : ∑ i : Fin (3 * (g + 1)), (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) +
      err) = 3 * ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) +
        3 * (g + 1) * err := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsum]
  linarith

end w648032

open w648032 in
theorem w623995 : w648032 := by
  intro w727006 hnext hgen w462571 G G' w513829
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ Real.log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  refine ⟨fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ _ z T hT hD => ?_,
    fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ hd z T hT hD => ?_⟩
  · refine w139008 w727006 hnext hgen w462571 w513829 g ρ hcard hρ
      (fun n => (G (n + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) _ (fun k hk => ?_)
      (fun n σ' ν' _ _ _ _ ρ' _ hc hb x v ht => hF n σ' ν' ρ' hc hb F x v ht) z T hT hD
    have h1 : (G (w996517 G g k + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast w409941 w727006 w513829 hk (finrank ℚ F)
    have hl := hL F
    have h0 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    show (G (w996517 G g k + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      3 * (g + 1) * ((G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h3 : (0 : ℝ) ≤ (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    have hg : (1 : ℝ) ≤ 3 * (g + 1) := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    nlinarith
  · refine w139008 w727006 hnext hgen w462571 w513829 g ρ hcard hρ (fun n => Real.log |(discr F : ℝ)| + G n) _
      (fun k hk => ?_) (fun n σ' ν' _ _ _ _ ρ' hgn hc hb x v ht =>
        (hF n σ' ν' ρ' hc hb F (hd.trans hgn) x v ht).imp_right fun h a b ha hb =>
          (h a b ha hb).trans_eq (by ring)) z T hT hD
    have h1 : (G (w996517 G g k) : ℝ) ≤ G' g := by
      exact_mod_cast w409941 w727006 w513829 hk 0
    have hl := hL F
    have hg : (0 : ℝ) < g + 1 := by positivity
    show Real.log |(discr F : ℝ)| + G (w996517 G g k) ≤
      3 * (g + 1) * (Real.log |(discr F : ℝ)| / (g + 1) + G' g)
    have h3 : 3 * ((g : ℝ) + 1) * (Real.log |(discr F : ℝ)| / (g + 1)) = 3 * Real.log |(discr F : ℝ)| := by
      field_simp
    have h4 : (G' g : ℝ) ≤ 3 * (g + 1) * G' g := by
      nlinarith [(Nat.cast_nonneg (G' g) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    rw [mul_add, h3]
    linarith

end w387988.w233111
