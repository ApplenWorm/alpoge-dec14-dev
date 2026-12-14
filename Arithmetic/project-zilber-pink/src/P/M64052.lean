import Mathlib
import P.M06560
import P.M35202
import P.M57252
import P.M83854
import P.M71663

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.G

open w099071 w211692 w160848 MvPolynomial
open w211692.Z (w608633 v088177 w754429)
open w598703 (w627172)

theorem w830822 {D : ℕ} {K : IntermediateField ℚ ℂ} (h : v715206 D K) : Countable K ∧ 1 ≤ D := by
  obtain ⟨r, t, K₀, -, hf, hD, rfl⟩ := h
  have : Countable (w099071.C.w297251 t) := R.w455873 (Set.countable_range t)
  have h1 : Countable K₀ := (Module.finBasis (w099071.C.w297251 t) K₀).equivFun.injective.countable
  exact ⟨h1, le_trans Module.finrank_pos hD⟩

theorem w266739 {m n : ℕ} (h : m ≤ n) : ex m ≤ ex n := w566885 3 (by omega)
theorem w522070 (n : ℕ) : 1 ≤ ex n := le_trans (by omega) (w765902 3 (n + 8))
theorem w118667 {m n a b : ℕ} (h : m ≤ n) (h' : a ≤ b) : ex m ^ a ≤ ex n ^ b :=
  (Nat.pow_le_pow_left (w266739 h) _).trans (Nat.pow_le_pow_right (w522070 n) h')

variable {A B D n δ v : ℕ} {ν : ℕ → ℕ}

theorem w115250 (h : v724991 A B ν n) {a b : ℕ} (hab : a ≤ b) :
    (4 * A * D * ν a) ^ (2 * w927159 B) ≤ (4 * A * D * ν b) ^ (2 * w927159 B) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.mono hab)) _

theorem w635171 (h : v724991 A B ν n) (hD : 1 ≤ D) (a : ℕ) : a ≤ (4 * A * D * ν a) ^ (2 * w927159 B) := by
  have h1 : 2 * w927159 B ≠ 0 := by unfold w927159; positivity
  have h2 : 0 < 4 * A * D := Nat.mul_pos (Nat.mul_pos (by norm_num) h.one) hD
  exact ((h.le a).trans (Nat.le_mul_of_pos_left _ h2)).trans (Nat.le_self_pow h1 _)

theorem w134970 (h : v724991 A B ν n) {m : ℕ} (hm : m ≤ n) : v724991 A B ν m :=
  ⟨h.one, h.abc, h.mono, h.le, fun k hk => h.w857491 k (hk.trans hm)⟩

theorem w852971 {m X Y : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) {x : Fin n → ℂ} (h : w594461 X (x ∘ e))
    (hX : X ≤ Y) : w594461 Y x := by
  obtain ⟨i, k, N, hN, h1, h2⟩ := h
  exact ⟨e i, e k, N, hN.trans hX, h1, fun h' => h2 (he h')⟩

theorem w294825 {K : IntermediateField ℚ ℂ} {y : Fin n → ℂ} (h : v568754 K δ v y) : w627172 K y ≤ v := by
  by_contra hc
  obtain ⟨I, hI, hi, -⟩ := R.v469795 (k := K) y
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := I) (n := v + 1) (by omega)
  obtain ⟨G, g1, -, w731638, w969539⟩ := h S hc
  exact g1 (R.w442990 hi (fun i h => hS (w731638 i h)) w969539)

theorem w847014 (phi : w364640) {K : IntermediateField ℚ ℂ} {ξ x : Fin n → ℂ}
    (h : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0) {N : ℕ} {i a : Fin n}
    (hN : w528275 N (ξ i) (ξ a)) : w528275 N (x i) (x a) := by
  have h1 : 1 ≤ N := by
    obtain ⟨τ, τ', e, -⟩ := hN
    refine Nat.pos_of_ne_zero fun h0 => τ'.ne_zero ?_
    rw [e, h0, Nat.cast_zero, zero_mul]
  obtain ⟨Φ, -, hΦ⟩ := phi N h1
  have e : ∀ y : Fin n → ℂ, aeval y (rename ![i, a] (map (algebraMap ℚ K) Φ)) = aeval ![y i, y a] Φ := fun y => by
    rw [aeval_rename, aeval_map_algebraMap, show y ∘ ![i, a] = ![y i, y a] from funext fun j => by fin_cases j <;> rfl]
  exact (hΦ _ _).1 ((e x).symm.trans (h _ ((e ξ).trans ((hΦ _ _).2 hN))))

theorem w756814 {K : IntermediateField ℚ ℂ} (h : v715206 D K) {ι : Type} [Fintype ι] {u : ι → ℂ}
    (hu : AlgebraicIndependent K u) : ∃ K', v715206 D K' ∧ K ≤ K' ∧ ∀ i, u i ∈ K' := by
  obtain ⟨r, t, K₀, ht, hf, hD, rfl⟩ := h
  let e := Fintype.equivFin (ι ⊕ Fin r)
  have h1 : AlgebraicIndependent ℚ (Sum.elim u t) := ht.sumElim_of_tower (S := K₀.restrictScalars ℚ) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨t j, K₀.algebraMap_mem ⟨t j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩⟩, rfl⟩) hu
  have hm : ∀ s, Sum.elim u t s ∈ w099071.C.w297251 (Sum.elim u t ∘ e.symm) := fun s =>
    IntermediateField.subset_adjoin _ _ ⟨e s, by simp⟩
  obtain ⟨K0, a, b, c⟩ := w526154.w599980 (F := w099071.C.w297251 t) (E := w099071.C.w297251 (Sum.elim u t ∘ e.symm))
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hm (.inr j))) K₀
  exact ⟨K0.restrictScalars ℚ, ⟨_, _, K0, h1.comp _ e.symm.injective, a, b.trans hD, rfl⟩, c,
    fun i => K0.algebraMap_mem ⟨_, hm (.inl i)⟩⟩

theorem w592367 {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') {x : Fin n → ℂ} {I : Finset (Fin n)}
    (hI : AlgebraicIndependent K fun i : I => x i) (hm : ∀ i : I, x i ∈ K') (h : v568754 K δ (v + I.card) x) (hδ : 1 ≤ δ) :
    v568754 K' δ v x := by
  intro S hS
  by_cases hd : Disjoint S I
  swap
  · obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨X i - C ⟨x i, hm ⟨i, h2⟩⟩, fun h0 => ?_, (totalDegree_sub_C_le _ _).trans ((totalDegree_X i).le.trans hδ),
      fun j hj => ?_, by simp⟩
    · have := congrArg (aeval (fun _ => x i + 1) : MvPolynomial (Fin n) K' →ₐ[K'] ℂ) h0
      simp at this
    · have := vars_sub_subset _ hj
      simp only [vars_X, vars_C, Finset.union_empty, Finset.mem_singleton] at this
      exact this ▸ h1
  obtain ⟨G, g1, g2, w731638, w969539⟩ := h (S ∪ I) (by rw [Finset.card_union_of_disjoint hd]; omega)
  letI : Algebra K K' := (IntermediateField.inclusion hK).toAlgebra
  haveI : IsScalarTower K K' ℂ := .of_algebraMap_eq fun _ => rfl
  have h1 : AlgebraicIndependent K fun i : I => (⟨x i, hm i⟩ : K') :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K K' ℂ) hI
  let g : Fin n → Fin n ⊕ I := fun i => if h : i ∈ I then .inr ⟨i, h⟩ else .inl i
  have hg : Function.Injective g := Function.LeftInverse.injective (g := Sum.elim id Subtype.val) fun i => by
    simp only [g]; split_ifs <;> rfl
  have h2 := (h1.sumElim_comp (algebraicIndependent_X (Fin n) K')).comp g hg
  generalize hf : Sum.elim X (algebraMap K' (MvPolynomial (Fin n) K') ∘ fun i : I => (⟨x i, hm i⟩ : K')) ∘ g = f at h2
  have f1 : ∀ i (h : i ∈ I), f i = C ⟨x i, hm ⟨i, h⟩⟩ := fun i h => by rw [← hf]; simp [g, h]
  have f2 : ∀ i, i ∉ I → f i = X i := fun i h => by rw [← hf]; simp [g, h]
  have e : bind₁ f (map (algebraMap K K') G) = aeval f G := by rw [← aeval_eq_bind₁, aeval_map_algebraMap]
  refine ⟨aeval f G, fun h0 => g1 (h2.eq_zero_of_aeval_eq_zero G h0), ?_, fun j hj => ?_, ?_⟩
  · refine (mem_restrictTotalDegree _ _ _).1 (R.w822656 (fun e => (restrictTotalDegree (Fin n) K' e).restrictScalars K)
      ((mem_restrictTotalDegree _ _ _).2 totalDegree_one.le)
      ((mem_restrictTotalDegree _ _ _).2 (totalDegree_one.le.trans zero_le_one))
      (fun a b p q hp hq => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans
        (add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))))
      f (fun i => (mem_restrictTotalDegree _ _ _).2 ?_) g2)
    by_cases hi : i ∈ I
    · rw [f1 i hi, totalDegree_C]; exact zero_le_one
    · rw [f2 i hi, totalDegree_X]
  · rw [← e] at hj
    obtain ⟨i, hi, hj⟩ := mem_vars_bind₁ _ _ hj
    by_cases hi' : i ∈ I
    · rw [f1 i hi', vars_C] at hj; simp at hj
    · rw [f2 i hi', vars_X, Finset.mem_singleton] at hj
      exact hj ▸ (Finset.mem_union.1 (w731638 i (vars_map _ _ hi))).resolve_right hi'
  · rw [← e, aeval_bind₁, aeval_map_algebraMap, ← w969539]
    congr 2
    funext i
    by_cases hi : i ∈ I
    · rw [f1 i hi, aeval_C]; rfl
    · rw [f2 i hi, aeval_X]

end w510821.G

namespace w510821

open w099071 w211692 w160848 MvPolynomial G w211692.Z.w798481
open w211692.Z (w608633 v088177 w754429)
open w598703 (w627172)

theorem w702534 : Core True → Core False := by
  intro h A B ν n δ D r v K x hy hK hδ _ hs hr hlt
  obtain ⟨I, hc, hI, ha⟩ := R.v469795 (k := K) x
  obtain ⟨K', h1, h2, h3⟩ := w756814 hK hI
  obtain ⟨w, rfl⟩ : ∃ w, v = w + I.card := ⟨v - I.card, by have := w294825 hs; omega⟩
  refine h A B ν n δ D r w K' x hy h1 hδ (fun _ i => w763076 _ K' (fun z hz => ?_) (ha i))
    (w592367 h2 hI h3 hs (by omega)) hr (by omega)
  exact (IntermediateField.adjoin_le_iff (T := IntermediateField.extendScalars h2)).2
    (by rintro _ ⟨j, rfl⟩; exact h3 j) hz

theorem w197155 : Core False → w254642 := by
  intro h A B ν n δ D K p q hy hK hδ hp hq hpq hd hlt
  have w960624 := w211692.Z.w100673.w314484
  have w046282 := w211692.Z.w100673.w032472
  obtain ⟨T', hT⟩ := w981380 p
  obtain ⟨x, hx, hr, hg⟩ := w960624 n q hq K (w830822 hK).1
  obtain ⟨w747348, w583709⟩ := w046282 n q hq x hx hg
  have hxp := w177671 hpq hx
  let e : Fin T'.card → Fin n := fun a => T'.equivFin.symm a
  have he : Function.Injective e := Subtype.val_injective.comp T'.equivFin.symm.injective
  have hm : T'.card ≤ n := by simpa using T'.card_le_univ
  have w217862 : w497635 (w687955 q) (sInf {r | w497635 (w687955 q) r}) := Nat.sInf_mem (s := {r | w497635 (w687955 q) r}) ⟨n, w556940 _⟩
  have htd : w455328 q ≤ w627172 K (v625225 T' x) := by
    have := hr.trans (w242810 w211692.S.w156001.w736230 w211692.Z.w197219.w942928 hT.1 hxp K)
    rw [← w598703.w645496.w447801] at this
    exact_mod_cast this
  have hst : v568754 K δ (w455328 p) (v625225 T' x) := fun S hS => by
    obtain ⟨G, w586492, g1, g2, w731638, w969539⟩ := hd (S.image e) (by rw [Finset.card_image_of_injective _ he, hS])
    obtain ⟨G', rfl⟩ := w526154.w332363 K w969539
    refine (R.w489194 he (y := x)).1 ⟨G', fun h0 => g1 (by rw [h0, map_zero]), ?_,
      fun i hi => w731638 (by rwa [vars_map_of_injective _ (algebraMap K ℂ).injective]),
      (aeval_map_algebraMap ℂ x G').symm.trans (hxp _ w586492)⟩
    rwa [totalDegree, support_map_of_injective _ (algebraMap K ℂ).injective] at g2
  obtain ⟨i, k, N, hN, hR⟩ := h A B ν _ δ D _ (w455328 p) K (v625225 T' x) (w134970 hy hm) hK hδ False.elim hst
    (w276130 hT.1 hxp ((w583709 _).1 w217862)) (by unfold w316019 at hlt; rw [← hT.2] at hlt; omega)
  exact ⟨e i, e k, N, hN.trans (w115250 hy (Nat.pow_le_pow_right (by omega) (w118667 hm (by omega)))), w747348 N _ _ hR.1,
    fun w264725 => w652806 w960624 w046282 p hp T' hT (e i) (T'.equivFin.symm i).2 (e k) (T'.equivFin.symm k).2 N
      fun y hy => ⟨w264725 y hy, fun h' => hR.2 (he h')⟩⟩

theorem w877726 : v952115 → w114032 → w166946 → w364640 → Core True := by
  intro w475049 acc wz phi A B ν n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ D r v K x hy hK hδ ha hs hr hlt
  classical
  have ha := ha trivial
  have h0 : w627172 K x ≤ 0 := w902030.w682469.w658368 x (Empty.elim) fun i => w902030.w682469.w172242.2 ((ha i).tower_top _)
  have e1 : ex n ≤ ex n ^ (n + 1) := Nat.le_self_pow (by omega) _
  have e2 : δ ≤ δ ^ ex n := Nat.le_self_pow (by have := w522070 n; omega) _
  have w694113 : δ ^ ex n ≤ δ ^ ex n ^ (n + 1) := Nat.pow_le_pow_right (by omega) e1
  unfold v568754 w287700 at hs
  choose! w639849 g1 g2 w731638 w969539 using hs
  let w413139 := (Finset.univ.filter fun S : Finset (Fin n) => S.card = v + 1).image w639849
  rcases w475049 A B ν n δ D r K x w413139 hy hK hδ ha hr (by omega) (fun G hG => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨g2 S (Finset.mem_filter.1 hS).2, w969539 S (Finset.mem_filter.1 hS).2⟩) with
    ht | ⟨σ, T, w145145, a, p, hT, w800729, hp, hacc, hj⟩
  · exact w852971 Function.injective_id ht (w115250 hy (e2.trans w694113))
  obtain ⟨k, x', J, T1, I, hk, pos, hc, hG, w217862⟩ := acc n K w413139 T w145145 a p (w830822 hK).1 hp w800729.2.1
    (fun i hi => (w800729.2.2.2 i hi).1) hacc
  obtain ⟨ξ, ⟨d1, d2, d3⟩, hl, hw⟩ := wz n δ K k x' J T1 I hk pos hδ
  have sp : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0 := fun G h => by
    have := w217862 G (d1 G h)
    rw [hj, ← comp_aeval_apply] at this
    exact (map_eq_zero σ).1 this
  have w573381 : w627172 K ξ ≤ v := w294825 (δ := δ) fun S hS => ⟨w639849 S, g1 S hS, g2 S hS, w731638 S hS,
    d2 _ (g2 S hS) (hG _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)))⟩
  by_cases hc' : ∃ i, i ∉ J ∧ ∃ b, i ≠ b ∧ ∃ N, w528275 N (ξ i) (ξ b)
  · obtain ⟨i, hi, b, w713276, N, hN⟩ := hc'
    exact ⟨i, b, N, ((hl i b N hi hN).trans w694113).trans (w635171 hy (w830822 hK).2 _), w847014 phi sp hN,
      fun h => absurd h w713276⟩
  have h1 := hw Jᶜ disjoint_compl_left fun i hi b _ w713276 N hN => hc' ⟨i, Finset.mem_compl.1 hi, b, w713276, N, hN⟩
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have w513829 : J.card < n := by
    obtain ⟨i, hi⟩ := pos.ne
    simpa using Finset.card_lt_univ_of_notMem (s := J) fun h => pos.ind.transcendental ⟨i, hi⟩ ((pos.mem i).1 h)
  let e : Fin J.card → Fin n := fun s => J.equivFin.symm s
  have he : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  have w977828 : ∀ s, e s ∈ J := fun s => (J.equivFin.symm s).2
  refine w852971 he (ih J.card w513829 (δ ^ ex n) D ((J \ w145145).image a).card (w627172 K fun i : J => ξ i) K (x ∘ e)
    (w134970 hy w513829.le) hK (hδ.trans e2) (fun _ i => ha _) (fun S hS => ?_) ?_ (by omega)) (w115250 hy ?_)
  · rcases d3 (S.image e) with hi | ⟨G, u1, w780697, w991243, u4⟩
    · have := w902030.w682469.w533814 (fun i : J => ξ i) (fun s : S.image e => ⟨s, by
        obtain ⟨s', -, h⟩ := Finset.mem_image.1 s.2
        exact h ▸ w977828 s'⟩) hi
      rw [Fintype.card_coe, Finset.card_image_of_injective _ he] at this
      omega
    · exact (R.w489194 he).1 ⟨G, u1, w780697, w991243, sp G u4⟩
  · have : Nonempty (Fin J.card) := ⟨⟨0, by omega⟩⟩
    have hc : ∀ b ∈ (J \ w145145).image a, ∃ s : Fin J.card, e s ∉ w145145 ∧ a (e s) = b := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      have : e (J.equivFin ⟨i, (Finset.mem_sdiff.1 hi).1⟩) = i := by simp [e]
      exact ⟨_, this.symm ▸ (Finset.mem_sdiff.1 hi).2, congrArg a this⟩
    choose! c c1 c2 using hc
    refine (w417590 _ _).2 ⟨((J \ w145145).image a).image c, Finset.card_image_le, fun i => ?_⟩
    by_cases hi : e i ∈ w145145
    · exact Or.inl ((w800729.1 _).1 hi)
    have hb : a (e i) ∈ (J \ w145145).image a := Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨w977828 i, hi⟩)
    obtain ⟨w966260, n1⟩ := (w800729.2.2.2 _ (c1 _ hb)).2.2
    obtain ⟨N2, w570428⟩ := (w800729.2.2.2 _ hi).2.2
    rw [c2 _ hb] at n1
    exact Or.inr ⟨_, Finset.mem_image_of_mem _ hb, w808587 (w099071.J.w744148 _ _ _ n1) w570428⟩
  · rw [← pow_mul, pow_succ' (ex n)]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (w118667 w513829.le w513829))

end w510821
