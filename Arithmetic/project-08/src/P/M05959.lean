module
public import P.M34407
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial w439130.w966260.w930355 w439130.w966260.w930355.w161731

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), ?_⟩
  show w526300 (P * Q) ≤ _
  rw [pow_add]
  exact (w748342 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

private theorem w524220 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ g fun i hi => (h i hi).1
  · show w526300 _ ≤ _
    refine (w192587 s f).trans ((Finset.prod_le_pow_card s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
    rw [← pow_mul, mul_comm]

private theorem w418337 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans ((Finset.sup_le fun i hi => (h i hi).1).trans (Nat.le_add_right _ _)),
    ?_⟩
  show w526300 _ ≤ _
  refine (w856059 s f).trans ((Finset.sum_le_card_nsmul s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
  rw [smul_eq_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

private theorem w903527 {σ τ : Type} {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show w526300 _ ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, w289370]

private theorem w522420 {ι : Type} [Fintype ι] {d g : ℕ} (β : ι → Fin d) (hι : Fintype.card ι ≤ g) :
    v992012 (g * d) (∏ l, X l ^ (β l : ℕ) : MvPolynomial ι ℤ) := by
  have h := w524220 (g := d) Finset.univ (fun l => (X l ^ (β l : ℕ) : MvPolynomial ι ℤ)) fun l _ => by
    refine ⟨(totalDegree_X_pow l _).le.trans (β l).2.le, ?_⟩
    show w526300 _ ≤ _
    rw [X_pow_eq_monomial, w289370]
    simpa using Nat.one_le_two_pow
  exact w586498 (Nat.mul_le_mul_right _ (by simpa using hι)) h

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show w526300 _ ≤ _
  rw [w775602]
  exact Nat.one_le_two_pow

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    _ ≤ G b := hG.2 b

private theorem w405602 {G : ℕ → ℕ} (hG : w767388 G) {x y b : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y + x ^ y + x + y ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : x ^ y ≤ (b + 2) ^ b :=
    (Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) hy)
  have h3 : x * y ≤ b * b := Nat.mul_le_mul hx hy
  have h2 : 1 ≤ (b + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  generalize (b + 2) ^ b = P at h1 h2 ⊢
  nlinarith

private theorem w817195 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (w : ι → K) : ∃ S : Finset ι, AlgebraicIndependent ℚ (fun s : S => w s) ∧
      ∀ l, ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (w l) fun s : S => w s) := by
  classical
  have h0 : (∅ : Finset ι) ∈ Finset.univ.filter fun S : Finset ι => AlgebraicIndependent ℚ (fun s : S => w s) := by
    have _ : IsEmpty (∅ : Finset ι) := ⟨fun s => Finset.notMem_empty _ s.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, h0⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun l hl => ?_⟩
  by_cases w604852 : l ∈ S
  · exact Option.some_ne_none (⟨l, w604852⟩ : S) (hl.injective (a₁ := some ⟨l, w604852⟩) (a₂ := none) rfl)
  · have w627888 : AlgebraicIndependent ℚ (fun s : (insert l S : Finset ι) => w s) := by
      have := (algebraicIndependent_equiv (Finset.subtypeInsertEquivOption w604852)).mpr hl
      convert this using 1
      funext y
      by_cases hy : (y : ι) = l
      · simp [Finset.subtypeInsertEquivOption, hy]
      · simp [Finset.subtypeInsertEquivOption, hy]
    have := hmax (insert l S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w627888⟩)
    rw [Finset.card_insert_of_notMem w604852] at this
    omega

private theorem w880652 {K σ : Type} [Field K] [CharZero K] (v : σ → K) (P : MvPolynomial σ ℤ) :
    aeval v P ∈ gen v := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

private theorem w468602 {K σ : Type} [CommRing K] (a : K) (v : σ → K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval v).toRingHom a = aeval (fun o : Option σ => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq =>
    simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢
    simp [hp, hq]
  | mul_X p o hp =>
    simp only [AlgHom.toRingHom_eq_coe] at hp ⊢
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w819474 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (w573381 : AlgebraicIndependent ℚ v) : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K) := by
  intro p q h
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply w573381
  rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_map_algebraMap]
  exact h

private theorem w759437 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (w573381 : AlgebraicIndependent ℚ v) {a : K} {d : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (hd : H.totalDegree ≤ d) (he : aeval (fun o : Option σ => o.elim a v) H = 0) :
    ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ gen v) ∧ a ^ n = ∑ i ∈ Finset.range n, e i * a ^ i := by
  set q := optionEquivLeft ℤ σ H with hq
  have w190203 : q ≠ 0 := by
    rw [hq, Ne, EmbeddingLike.map_eq_zero_iff]
    exact hH
  set c := aeval v q.leadingCoeff with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hc, ← map_zero (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K)] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr w190203 (w819474 w573381 h0)
  refine ⟨q.natDegree, ?_, fun i => -aeval v (q.coeff i) / c, fun i => ?_, ?_⟩
  · rw [hq, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hd
  · exact div_mem (neg_mem (w880652 v _)) (w880652 v _)
  · have h0 := w468602 a v H
    rw [he, ← hq, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
    have hs : ∑ i ∈ Finset.range q.natDegree, aeval v (q.coeff i) * a ^ i = -(c * a ^ q.natDegree) :=
      eq_neg_of_add_eq_zero_left h0
    rw [Finset.sum_congr rfl fun i _ => show -aeval v (q.coeff i) / c * a ^ i =
      aeval v (q.coeff i) * a ^ i * (-c⁻¹) by ring, ← Finset.sum_mul, hs]
    field_simp

private theorem w727132 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (L : IntermediateField ℚ K)
    (w : ι → K) (d : ℕ)
    (hw : ∀ l, ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i)
    (α : ι → ℕ) :
    ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) := by
  suffices h : ∀ s, ∀ α : ι → ℕ, ∑ l, α l = s →
      ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) from h _ α rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro α hs
  by_cases hα : ∀ l, α l < d
  · exact Submodule.subset_span ⟨fun l => ⟨α l, hα l⟩, rfl⟩
  push Not at hα
  obtain ⟨l, hl⟩ := hα
  obtain ⟨n, hn, e, w842380, he⟩ := hw l
  have w728137 : ∀ i, ∏ k, w k ^ Function.update α l (α l - n + i) k =
      w l ^ (α l - n + i) * ∏ k ∈ Finset.univ.erase l, w k ^ α k := by
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsplit : w l ^ α l = w l ^ (α l - n) * w l ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (hn.trans hl)]
  have key : ∏ k, w k ^ α k =
      ∑ i ∈ Finset.range n, e i * ∏ k, w k ^ Function.update α l (α l - n + i) k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hsplit, he, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w728137, pow_add]
    ring
  rw [key]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hlt : ∑ k, Function.update α l (α l - n + i) k < s := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ l), ← hs,
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l) α]
    have := Finset.mem_range.mp hi
    omega
  have hmem := ih _ hlt _ rfl
  have := Submodule.smul_mem _ (⟨e i, w842380 i⟩ : L) hmem
  rwa [Algebra.smul_def] at this

private theorem w613261 {K ι : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) (w : ι → K)
    (hL : ∀ l, IsAlgebraic L (w l)) {x : K} (hx : x ∈ gen w) :
    x ∈ Algebra.adjoin L (Set.range w) ∧ IsAlgebraic L x := by
  have h1 : x ∈ IntermediateField.adjoin L (Set.range w) := by
    have : gen w ≤ (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L (Set.range w))
    exact this hx
  refine ⟨?_, ?_⟩
  · rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by rintro _ ⟨l, rfl⟩; exact hL l)]
    exact h1
  · have := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range w)
      (by rintro _ ⟨l, rfl⟩; exact (hL l).isIntegral)
    exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, h1⟩ : IntermediateField.adjoin L (Set.range w))).algHom
      (IntermediateField.val _)

private theorem w923875 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (L : IntermediateField ℚ K) (w : ι → K) (V : Submodule L K)
    (hV : ∀ α : ι → ℕ, ∏ l, w l ^ α l ∈ V) {x : K} (hx : x ∈ Algebra.adjoin L (Set.range w)) : x ∈ V := by
  classical
  have h3 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin L (Set.range w)) := hx
  rw [Algebra.adjoin_eq_span] at h3
  refine Submodule.span_le.mpr ?_ h3
  intro z hz
  have : ∃ α : ι → ℕ, z = ∏ l, w l ^ α l := by
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨l, rfl⟩ := hz
      exact ⟨Pi.single l 1, by simp [Pi.single_apply, pow_ite]⟩
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨α, rfl⟩ := ha
      obtain ⟨β, rfl⟩ := hb
      exact ⟨α + β, by simp [pow_add, Finset.prod_mul_distrib]⟩
  obtain ⟨α, rfl⟩ := this
  exact hV α

theorem w180071 : w621287 := by
  intro G G' hL hR hD w290141 hSA E g ι _ w x hw hx hxw
  classical
  have hG := hL.1
  obtain ⟨S, hS, w578199⟩ := w817195 w
  let E' : w198150 := ⟨E.K, S, fun s => w s, hS⟩
  let L : IntermediateField ℚ E.K := gen fun s : S => w s
  have w560680 : Fintype.card S ≤ g := by
    rw [Fintype.card_coe]
    exact S.card_le_univ.trans hw.2.1
  have hrel : ∀ a : E.K, w854558 g E.y a →
      ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim a fun s : S => w s) →
      w854558 (G (g + 1)) (fun s : S => w s) a := by
    intro a ha hna
    refine hD E (g + 1) (Option S) _ ⟨hw.1.trans (Nat.le_succ g), ?_, fun o => ?_⟩ hna
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none => exact w968506 (Nat.le_succ g) ha
      | some s => exact w968506 (Nat.le_succ g) (hw.2.2 s)
  have hwl : ∀ l, w854558 (G (g + 1)) (fun s : S => w s) (w l) := fun l => hrel _ (hw.2.2 l) (w578199 l)
  have halg : ∀ l, IsAlgebraic L (w l) := by
    intro l
    have h := mt (hS.option_iff_transcendental (w l)).mpr (w578199 l)
    rw [← IntermediateField.transcendental_adjoin_iff] at h
    exact not_not.mp h
  set d := G (g + 1)
  have w462571 : ∀ l, ∃ n ≤ d, ∃ e : ℕ → E.K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i := by
    intro l
    obtain ⟨H, hH, hb, he⟩ := hwl l
    exact w759437 hS hH hb.1 he
  let m : (ι → Fin d) → E.K := fun β => ∏ l, w l ^ (β l : ℕ)
  obtain ⟨w989460, w183303⟩ := w613261 L w halg hxw
  have w797950 : x ∈ Submodule.span L (Set.range m) :=
    w923875 L w _ (w727132 L w d w462571) w989460
  have hxs : w854558 d (fun s : S => w s) x := hrel x hx fun h =>
    (IntermediateField.transcendental_adjoin_iff.mpr ((hS.option_iff_transcendental x).mp h)) w183303
  have hgd : g + 1 < d := w331226 hG _
  set g2 := d * g + d ^ g + d + g with hg2
  have hm : ∀ β, w854558 (G g2) (fun s : S => w s) (m β) := by
    intro β
    refine (hR E' g2 ι).1 w (m β) (fun l => w968506 (by omega) (hwl l))
      ⟨∏ l, X l ^ (β l : ℕ), 1, w586498 ?_ (w522420 β hw.2.1), w002415 g2, by simp, by simp [m]⟩
    rw [hg2, mul_comm g d]
    omega
  set w731638 := G g2 with hg3
  have h23 : g2 < w731638 := w331226 hG _
  have hN : Fintype.card (ι → Fin d) ≤ g2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have := Nat.pow_le_pow_right (show 0 < d by omega) hw.2.1
    omega
  have w977455 : E'.w889322 w731638 m := ⟨by show Fintype.card S ≤ w731638; omega, by omega, hm⟩
  obtain ⟨c, hc, hxc⟩ := hSA E' w731638 L (ι → Fin d) m x
    (fun s => IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩) w977455 (w968506 (by omega) hxs) w797950
  set w969539 := G w731638 with w504046
  have w341115 : w731638 < w969539 := w331226 hG _
  have hq : ∀ β, w913216 (G w969539) (fun s : S => w s) (c β) := fun β =>
    w290141 E' w969539 (c β) (by show Fintype.card S ≤ w969539; omega) (hc β).1 (hc β).2
  choose a b hab using hq
  set w120277 := G w969539 with w199096
  set N := Fintype.card (ι → Fin d) with w902749
  have hA : v992012 (w120277 + N * w120277 + g * d + N) (∑ β, (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) := by
    have := w418337 (g := w120277 + N * w120277 + g * d) Finset.univ (fun β : ι → Fin d => (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) fun β _ => by
      refine w586498 ?_ (w248387 (w248387 (w903527 _ (hab β).1)
        (w524220 _ _ fun β' _ => w903527 _ (hab β').2.1)) (w522420 β hw.2.1))
      have : (Finset.univ.erase β).card ≤ N := (Finset.card_erase_le).trans (by simp [w902749])
      have := Nat.mul_le_mul_right w120277 this
      omega
    simpa [w902749] using this
  have hB : v992012 (N * w120277) (∏ β, rename Subtype.val (b β)) := by
    simpa [w902749] using w524220 Finset.univ _ fun β _ => w903527 Subtype.val (hab β).2.1
  have h1 : g + 1 ≤ G g := w331226 hG g
  have w600512 : d ≤ G (G g) := hG.1 h1
  have hgB : g ≤ G (G g) := (Nat.le_succ g).trans (h1.trans (w331226 hG _).le)
  have h2 : g2 ≤ G (G (G g)) := by
    have := w405602 hG w600512 hgB
    rw [hg2]
    omega
  have h3 : w731638 ≤ G (G (G (G g))) := hG.1 h2
  have h4 : w969539 ≤ G (G (G (G (G g)))) := hG.1 h3
  have h5 : w120277 ≤ G (G (G (G (G (G g))))) := hG.1 h4
  set B := G (G (G (G (G (G g)))))
  have h2B : g2 ≤ B := by
    have := w331226 hG (G (G (G (G (G g)))))
    have := w331226 hG (G (G (G (G g))))
    have := w331226 hG (G (G (G g)))
    omega
  have hT : w120277 + N * w120277 + g * d + N ≤ G' g := by
    have w424931 := w405602 hG (le_refl B) (le_refl B)
    have w808111 : B ≤ B ^ B := Nat.le_self_pow (by have := w331226 hG (G (G (G (G (G g))))); omega) B
    have w762611 : N * w120277 ≤ B * B := Nat.mul_le_mul (by omega) h5
    have w291961 : g * d ≤ g2 := by rw [hg2, mul_comm g d]; omega
    have h7 : G B ≤ G^[99] g := by
      have := Function.monotone_iterate_of_id_le (f := G) (fun b => (w331226 hG b).le)
        (show 7 ≤ 99 by norm_num) g
      exact this
    have := hL.2 g
    omega
  refine ⟨_, _, w586498 hT hA, w586498 ((by omega : N * w120277 ≤ w120277 + N * w120277 + g * d + N).trans hT) hB,
    ?_, ?_⟩
  · simp only [map_prod, aeval_rename]
    exact Finset.prod_ne_zero_iff.mpr fun β _ => (hab β).2.2.1
  · simp only [map_sum, map_mul, map_prod, aeval_rename, map_pow, aeval_X]
    rw [hxc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hb : aeval (w ∘ Subtype.val) (b β) * c β = aeval (w ∘ Subtype.val) (a β) := (hab β).2.2.2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β), ← hb]
    simp only [m]
    ring

end w439130.V.w618655.v074912
