import Mathlib
import P.M06560
import P.M83854
import P.M11759
import P.M54936
import P.M68264

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.G

open w099071 w211692 MvPolynomial w902030.w682469 w211692.Z.w798481
open w598703 (w627172)

theorem w283887 {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), ⇑D' = ⇑D ∧ (∀ u, u ∈ C ↔ D u = 0) ∧ IsAlgClosed C ∧
      ∀ u, IsAlgebraic C u → D u = 0 := by
  let C : IntermediateField ℚ ℂ :=
    { carrier := {u | D u = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a * b) = 0 by rw [D.leibniz, ha, hb]; simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a + b) = 0 by rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap (⟨_, k.algebraMap_mem r⟩ : k)
      inv_mem' := fun a (ha : D a = 0) => show D a⁻¹ = 0 by rw [D.leibniz_inv, ha, smul_zero] }
  let D' : Derivation C ℂ ℂ := Derivation.mk' ⟨⟨D, D.map_add⟩, fun c u => by
    show D ((c : ℂ) * u) = (c : ℂ) * D u
    rw [D.leibniz, show D c = 0 from c.2]; simp⟩ fun a b => D.leibniz a b
  have ha : ∀ u, IsAlgebraic C u → D u = 0 := fun u hu => by
    have h1 := D'.map_aeval (minpoly C u) u
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      ((minpoly.irreducible hu.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine ⟨C, D', rfl, fun _ => Iff.rfl, IsAlgClosed.of_exists_root _ fun p _ hp => ?_, ha⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (Polynomial.degree_pos_of_irreducible hp).ne'
  refine ⟨⟨z, ha z ⟨p, hp.ne_zero, hz⟩⟩, (algebraMap C ℂ).injective ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  exact hz

theorem w956528 (rat : w275580) {C : IntermediateField ℚ ℂ} (D : Derivation C ℂ ℂ) [IsAlgClosed C] (hC : ∀ u, D u = 0 → u ∈ C)
    {ι : Type} [Fintype ι] [Nonempty ι] (t P Q R : ι → ℂ) (h : ∀ i, D (t i) ≠ 0 ∧ w069822 D (t i) (P i) (Q i) (R i))
    (hn : ∀ i k, i ≠ k → ∀ N, ¬ w528275 N (w178212 Q R i) (w178212 Q R k)) :
    Fintype.card ι + 1 ≤ w627172 C t + w627172 C (w178212 Q R) := by
  rcases w211692.v527048.w602814 C ℂ D (fun f hf => ⟨⟨f, hC f hf⟩, rfl⟩) ι t P Q R (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2) with h1 | ⟨i, k, hik, h1, h2⟩
  · rw [← w598703.w645496.w447801, ← w598703.w645496.w447801] at h1
    exact_mod_cast h1
  obtain ⟨H, H0, w134706⟩ := w211692.Z.w190411.w400976 _ _ h1
  obtain ⟨G, w400965, w985113⟩ := w211692.Z.w190411.w400976 _ _ h2
  have e : ∀ f : ι → ℂ, f ∘ ![i, k] = ![f i, f k] := fun f => funext fun j => by fin_cases j <;> rfl
  obtain ⟨N, -, hN⟩ := rat C D (t ∘ ![i, k]) (P ∘ ![i, k]) (Q ∘ ![i, k]) (R ∘ ![i, k]) H G (fun j => h _) H0 w400965
    (by rwa [e]) (by rw [← e] at w985113; exact w985113)
  exact (hn i k hik N hN).elim

theorem w434616 {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) {t P Q R : ℂ} (h : w069822 D t P Q R) :
    D (1728 * Q ^ 3 / (Q ^ 3 - R ^ 2)) = 0 ↔ D t = 0 := by
  obtain ⟨h0, -, hQ, hR⟩ := h
  have hd := sub_ne_zero.2 h0
  have e := div_mul_cancel₀ (1728 * Q ^ 3) hd
  generalize 1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = x at e ⊢
  have c : D 1728 = 0 := by exact_mod_cast D.map_natCast 1728
  have e' := congrArg D (show x * (Q * Q * Q - R * R) = 1728 * (Q * Q * Q) by linear_combination e)
  simp only [D.leibniz, map_sub, smul_eq_mul, c, hQ, hR] at e'
  have key : D x * (Q ^ 3 - R ^ 2) = -20736 * Q ^ 2 * R * D t := by linear_combination e' - 12 * P * D t * e
  refine ⟨fun hx => by_contra fun ht => ?_, fun ht => (mul_eq_zero.1 (by rw [key, ht, mul_zero])).resolve_right hd⟩
  rw [hx, zero_mul] at key
  have q0 : Q ≠ 0 := fun q => by
    rw [q, map_zero] at hQ
    have : R = 0 := by have := (mul_eq_zero.1 hQ.symm).resolve_left ht; linear_combination (-1 / 4) * this
    exact h0 (by rw [q, this]; ring)
  have w575353 : R ≠ 0 := fun r => by
    rw [r, map_zero] at hR
    exact pow_ne_zero 2 q0 (by have := (mul_eq_zero.1 hR.symm).resolve_left ht; linear_combination (-1 / 6) * this)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 q0)) w575353) ht key.symm

theorem w459094 {C : IntermediateField ℚ ℂ} {S : Set ℂ} {p : Polynomial ℂ} {u : ℂ} (h0 : p ≠ 0)
    (hc : ∀ d, p.coeff d ∈ w190958 C S) (hu : p.eval u = 0) : u ∈ w190958 C S := by
  let L := algebraicClosure (IntermediateField.adjoin C S) ℂ
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L ℂ) p).2
    fun d => ⟨⟨_, mem_algebraicClosure_iff.2 (w172242.1 (hc d))⟩, rfl⟩)
  exact w172242.2 (IsAlgebraic.restrictScalars _ (S := L)
    ⟨q, fun h => h0 (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at hu⟩)

theorem w918417 {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T : Finset (Fin n)) :
    ∃ I ⊆ T, I.card = w627172 k (fun i : T => x i) ∧ AlgebraicIndependent k (fun i : I => x i) ∧
      ∀ a ∈ T, x a ∈ w190958 k (x '' (I : Set (Fin n))) := by
  obtain ⟨I, h1, h2, h3⟩ := R.v469795 (k := k) fun i : T => x i
  have hm : ∀ i : I.map (Function.Embedding.subtype _), ∃ j : I, j.1.1 = i.1 := fun i =>
    (Finset.mem_map.1 i.2).elim fun j e => ⟨⟨j, e.1⟩, e.2⟩
  choose f hf using hm
  refine ⟨I.map (Function.Embedding.subtype _), fun i hi => (Finset.mem_map.1 hi).elim fun j e => e.2 ▸ j.2,
    (Finset.card_map _).trans h1, ?_, fun a ha => w414177 ?_ (w172242.2 (h3 ⟨a, ha⟩))⟩
  · have := h2.comp f fun i i' e => Subtype.ext (by rw [← hf i, ← hf i', e])
    rwa [show (fun i : I => x i.1.1) ∘ f = fun i => x i.1 from funext fun i => congrArg x (hf i)] at this
  · rintro _ ⟨j, rfl⟩
    exact w768784 _ ⟨j.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ j.2), rfl⟩

theorem v537254 (rat : w275580) {n : ℕ} (w456038 : IntermediateField ℚ ℂ) (w361913 : Countable w456038) (hq : algebraicClosure ℚ ℂ ≤ w456038)
    (D : Derivation w456038 ℂ ℂ) (t P Q R : Fin n → ℂ) (g : Fin n → Fin 2 → Fin 2 → ℂ) (s c : ℂ) (T w145145 : Finset (Fin n))
    (a : Fin n → Fin n) (H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ)) (a1 : ∀ i ∈ w145145, a i = i)
    (a2 : ∀ i, i ∉ w145145 → a i ∈ T) (w713276 : ∃ i, D (t i) ≠ 0) (hR : ∀ i, w069822 D (t i) (P i) (Q i) (R i)) (c1 : c ∈ w456038)
    (c0 : c ≠ 0) (hH : ∀ i r r' d e, ((H i r r').coeff d).coeff e ∈ w456038)
    (hg : ∀ i r r', (H i r r').map (Polynomial.evalRingHom s) ≠ 0 ∧ (H i r r').evalEval s (g i r r') = 0)
    (hd : ∀ i, g i 0 0 * g i 1 1 - g i 0 1 * g i 1 0 ≠ 0) (hc : ∀ i ∈ w145145, g i 1 0 ≠ 0)
    (hm : ∀ i, g i 0 0 * (c * t (a i)) + g i 0 1 - c * t i * (g i 1 0 * (c * t (a i)) + g i 1 1) = 0) :
    ∃ (k : IntermediateField ℚ ℂ) (J T1 I : Finset (Fin n)), w456038 ≤ k ∧ v010796 k (w178212 Q R) J T1 I ∧
      T1.card + ((J \ w145145).image a).card ≤ I.card + T.card := by
  classical
  obtain ⟨C, D', w121947, w922812, ac, hC⟩ := w283887 D
  have w759520 : w456038 ≤ C := fun u hu => (w922812 u).2 (D.map_algebraMap (⟨u, hu⟩ : w456038))
  obtain ⟨J, w513829⟩ : ∃ J : Finset (Fin n), ∀ i, i ∈ J ↔ D (t i) = 0 := ⟨Finset.univ.filter fun i => D (t i) = 0, by simp⟩
  have hx : ∀ i, D (w178212 Q R i) = 0 ↔ i ∈ J := fun i => (w434616 D (hR i)).trans (w513829 i).symm
  obtain ⟨T1, t1, t2, w823203⟩ := w211692.Z.w190411.w618697 Jᶜ (fun i k => ∃ N, w528275 N (w178212 Q R i) (w178212 Q R k))
    (fun i k ⟨N, h⟩ => ⟨N, w099071.J.w744148 _ _ _ h⟩) fun i => ⟨1, w660418 _⟩
  obtain ⟨i0, w802658⟩ := w713276
  obtain ⟨w277002, w055743, -⟩ := w823203 i0 (Finset.mem_compl.2 (mt (w513829 i0).1 w802658))
  have : Nonempty T1 := ⟨⟨w277002, w055743⟩⟩
  have h1 := w956528 rat D' (fun u hu => (w922812 u).2 (w121947 ▸ hu)) (fun i : T1 => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
    (fun i => by rw [w121947]; exact ⟨mt (w513829 i).2 (Finset.mem_compl.1 (t1 i.2)), hR i⟩)
    fun i k hik N hN => t2 i i.2 k k.2 (fun e => hik (Subtype.ext e)) ⟨N, hN⟩
  change _ ≤ _ + w627172 C fun i : T1 => w178212 Q R i at h1
  generalize w178212 Q R = x at *
  let k := IntermediateField.adjoin ℚ ((w456038 : Set ℂ) ∪ x '' (J : Set (Fin n)))
  have w887674 : w456038 ≤ k := fun u hu => IntermediateField.subset_adjoin _ _ (Or.inl hu)
  have w890725 : ∀ i ∈ J, x i ∈ k := fun i hi => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hi, rfl⟩)
  have w730600 : k ≤ C := IntermediateField.adjoin_le_iff.2 (by
    rintro _ (h | ⟨i, hi, rfl⟩)
    exacts [w759520 h, (w922812 _).2 ((hx i).2 hi)])
  have hmem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i) := fun i => ⟨fun h => isAlgebraic_algebraMap (⟨x i, w890725 i h⟩ : k),
    fun h => (hx i).1 (hC _ (w763076 k C w730600 h))⟩
  obtain ⟨I, w674330, w399631, w514551, w532452⟩ := w918417 k x T1
  have h2 : w627172 C (fun i : T1 => x i) ≤ I.card := by
    let : Algebra k C := (IntermediateField.inclusion w730600).toAlgebra
    have : IsScalarTower k C ℂ := .of_algebraMap_eq fun _ => rfl
    have := w211692.S.w156001.w588264 k C ℂ (Set.range fun i : T1 => x i)
    rw [← w598703.w645496.w447801, ← w598703.w645496.w447801, ← w399631] at this
    exact_mod_cast this
  have hsub : (J \ w145145).image a ⊆ T := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact a2 i (Finset.mem_sdiff.1 hi).2
  have h3 : w627172 C (fun i : T1 => t i) ≤ Fintype.card (Option ↥(T \ (J \ w145145).image a)) := by
    let gen : Option ↥(T \ (J \ w145145).image a) → ℂ := fun o => o.elim s fun b => t b
    have w778375 : ∀ o, gen o ∈ w190958 C (Set.range gen) := fun o => w768784 _ ⟨o, rfl⟩
    have w857491 : ∀ u, u ^ 2 ∈ w190958 C (Set.range gen) → u ∈ w190958 C (Set.range gen) := fun u => w451799 two_pos
    have w473844 : ∀ u ∈ C, u ∈ w190958 C (Set.range gen) := fun u hu => (w190958 C _).algebraMap_mem ⟨u, hu⟩
    have gg : ∀ i r r', g i r r' ∈ w190958 C (Set.range gen) := fun i r r' => w459094 (hg i r r').1 (fun d => by
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
      exact sum_mem fun e _ => mul_mem (w473844 _ (w759520 (hH i r r' d e))) (pow_mem (w778375 none) _))
      ((Polynomial.map_evalRingHom_eval _ _ _).trans (hg i r r').2)
    refine w658368 _ gen fun i => ?_
    generalize w190958 C (Set.range gen) = L at *
    have w809109 := w473844 c (w759520 c1)
    have w317680 : ∀ u, c * u ∈ L → u ∈ L := fun u h => w620714 h w809109 c0 (mul_comm _ _)
    have hT : ∀ b ∈ T, c * t b ∈ L := fun b hb => by
      by_cases h : b ∈ (J \ w145145).image a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have z := mul_mem w809109 (w473844 _ ((w922812 _).2 ((w513829 i).1 (Finset.mem_sdiff.1 hi).1)))
        refine w620714 (sub_mem (mul_mem z (gg i 1 1)) (gg i 0 1)) (sub_mem (gg i 0 0) (mul_mem z (gg i 1 0)))
          (fun h0 => hd i ?_) (by linear_combination hm i)
        linear_combination (g i 1 1 + g i 1 0 * (c * t (a i))) * h0 - g i 1 0 * hm i
      · exact mul_mem w809109 (w778375 (some ⟨b, Finset.mem_sdiff.2 ⟨hb, h⟩⟩))
    refine w317680 _ ?_
    obtain ⟨i, -⟩ := i
    have m := hm i
    by_cases hi : i ∈ w145145
    · rw [a1 i hi] at m
      have w := sub_mem (gg i 1 1) (gg i 0 0)
      have v := add_mem (gg i 1 0) (gg i 1 0)
      have := w857491 (c * t i * (g i 1 0 + g i 1 0) + (g i 1 1 - g i 0 0)) (by
        convert add_mem (mul_mem w w) (mul_mem v (add_mem (gg i 0 1) (gg i 0 1))) using 1
        linear_combination (-4 * g i 1 0) * m)
      exact w620714 (sub_mem this w) v (fun h0 => hc i hi (by linear_combination (1 / 2) * h0)) (by ring)
    · have z := hT _ (a2 i hi)
      refine w620714 (add_mem (mul_mem (gg i 0 0) z) (gg i 0 1)) (add_mem (mul_mem (gg i 1 0) z) (gg i 1 1))
        (fun h0 => hd i ?_) (by linear_combination -m)
      linear_combination (g i 0 0 - g i 1 0 * (c * t i)) * h0 - g i 1 0 * m
  rw [Fintype.card_option, Fintype.card_coe, Finset.card_sdiff_of_subset hsub] at h3
  rw [Fintype.card_coe] at h1
  have h4 := Finset.card_le_card hsub
  refine ⟨k, J, T1, I, w887674, ⟨w510821.R.w455873 ((Set.countable_coe_iff.1 w361913).union (J.finite_toSet.image x).countable),
    hq.trans w887674, hmem, w674330, Finset.card_pos.1 (w399631 ▸ w121534 _ (i := ⟨w277002, w055743⟩)
      (mt (hmem w277002).2 (Finset.mem_compl.1 (t1 w055743)))), w514551, fun i => ?_, fun i hi => w823203 i (Finset.mem_compl.2 hi)⟩, by omega⟩
  by_cases hi : i ∈ J
  · exact ((hmem i).1 hi).tower_top _
  obtain ⟨b, hb, N, hN⟩ := w823203 i (Finset.mem_compl.2 hi)
  exact w172242.1 (w414177 (Set.singleton_subset_iff.2 (w532452 b hb)) (w172242.2 (w211692.Z.w190411.w234787 k (hq.trans w887674) _ _
    (w211692.Z.w197219.w942928 N _ _ (w099071.J.w744148 _ _ _ hN)))))

end w510821.G
