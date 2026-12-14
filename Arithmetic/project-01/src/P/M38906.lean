import P.M26410
import P.M85573
import P.M18263

set_option autoImplicit false
noncomputable section
namespace w299695.Y
open w810138 Matrix MvPolynomial w434710
variable {g : ℕ} {𝓕 : Set (w300491 g → ℂ)} {Γ : Subgroup (w467740 g)} {S V W W' : Set (w300491 g)}

theorem v121055 (h : v556251 𝓕 W) : W ⊆ w499241 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem v832321 (h : v006856 𝓕 Γ) (W) : BddAbove (v043199 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, v121055 (h2 i).1.1⟩⟩)

theorem v815322 (h : v006856 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (v832321 h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem w487861 (h : v006856 𝓕 Γ) (a : w989219 𝓕 W) (b : w989219 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := v043199 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (v832321 h W)
  unfold dim
  generalize sSup (v043199 𝓕 W) = n at c h1 h2
  refine le_csSup (v832321 h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem w501338 (h : v006856 𝓕 Γ) {P : Set (w300491 g) → Prop} (hP : ∀ Y, P Y → w989219 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => v815322 h (v121055 (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (w487861 h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem v834731 (τ : w300491 g) : v089970 (1 : v460876 g ℤ) τ = τ := by
  rw [v089970, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem w987551 (h : v006856 (w382262 Γ) Γ) (c : v556251 (w382262 Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = v089970 γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨v121055 (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem v397461 (h : v006856 (w382262 Γ) Γ) (hV : w989219 (w382262 Γ) V) (l : IsLeast {S | w733592 Γ S ∧ V ⊆ S} S) {T τ}
    (t : w733592 Γ T) (d : dim (w382262 Γ) V + dim (w382262 Γ) T < dim (w382262 Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, w061664 (w382262 Γ) Γ V W ∧ τ ∈ W ∧ dim (w382262 Γ) W < dim (w382262 Γ) V := by
  obtain ⟨W, w247127, ⟨a, b, c⟩, w187560⟩ := w501338 h (P := fun Y => w989219 (w382262 Γ) Y ∧ Y ⊆ V ∧
    w316019 (w382262 Γ) Γ Y ≤ dim (w382262 Γ) T) (fun _ p => p.1) ⟨h.1 τ (v121055 hV.1 hτ.1), w987551 h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, w733592 Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = v089970 γ.1 τ} ⊆ S ∧ dim (w382262 Γ) S = n})
        ⟨T, t, w987551 h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [w316019]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (w187560 ⟨y, s2, n.trans c⟩ s1.1)⟩, w247127 ⟨1, Γ.one_mem, (v834731 τ).symm⟩,
    w487861 h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, w733592 Γ S ∧ W ⊆ S ∧ dim (w382262 Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := v815322 h (l.2 ⟨a', b'⟩)
  simp only [w316019] at c
  omega

theorem v325863 {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem w391864 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← v325863 hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem w754557 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, w391864 hP h0, h, mul_zero, mul_zero, map_zero]
theorem w321235 (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : w042895 K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : v715206.v893965 K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (w754557 hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((w391864 hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem w951351 (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, v715206.v893965 K n {x i}) :
    v715206.v893965 K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, w079641⟩ := ih
    obtain ⟨L', _, w166225, w285968⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 w166225
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (w285968 rfl)) fun y hy => (le_sup_left : L ≤ _) (w079641 hy)
theorem w890148 (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w364572 (h : v006856 (w382262 Γ) Γ) (f : w133511 Γ K M ω ω' V) : w361060 Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => w733592 Γ Y ∧ Y ⊆ V) Q} ⊆ {W | w061664 (w382262 Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have w456038 := Nat.sInf_le (s := {n | ∃ S, w733592 Γ S ∧ Q ⊆ S ∧ dim (w382262 Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, w475049⟩ := Nat.sInf_mem (s := {n | ∃ S, w733592 Γ S ∧ W ⊆ S ∧ dim (w382262 Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := w487861 h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [w316019]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, w087246, w105579⟩ := w501338 h (P := fun Y => w733592 Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 w105579, w087246⟩

theorem w953682 (h : v006856 (w382262 Γ) Γ) (hn : ∀ τ ∈ w499241 g, w814753 M τ ≠ 0) (f : w133511 Γ K M ω ω' V) :
    w515360 Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (w300491 g)) (hW : w061664 (w382262 Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := v397461 h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = v089970 γ.1 x} := fun x hx => by_contra fun n => by
    have := w487861 h (h.1 _ (v121055 o.1.1 hx)) o.1 ⟨w987551 h o.1.1 hx, n⟩
    omega
  obtain ⟨w398810, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (w382262 Γ) W = 0 by omega] at w398810
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (w987551 h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (v121055 hV.1 hτ.1))
  obtain ⟨L, l1, w079641, w166225⟩ := w951351 K.toSubfield Finset.univ (v455516 M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, w456038, w475049, w303567, w824431⟩ := w398810 ![c₀, i]
    obtain ⟨L, a, b, c⟩ := w321235 K.toSubfield w475049 w303567 (x := w814753 M τ ∘ ![c₀, i]) h0 (w824431 τ m)
    exact ⟨L, a, b.trans (Nat.le_floor w456038), c⟩
  refine ⟨L, l1, by simpa [two_mul] using w079641, fun c₁ c => ?_⟩
  have := div_mem (w166225 ⟨c, Finset.mem_univ c, rfl⟩) (w166225 ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [v455516, v455516, div_div_div_cancel_right₀ h0] at this

theorem v255836 (f : w409063) (hl : w816164 g M 𝒯) (hG : w818897 g M) (hΓ : Over Γ M) (hV : w989219 (w382262 Γ) V) :
    ∃ c : Fin (dim (w382262 Γ) V + 1) → w529675 g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (w382262 Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (w814753 M τ ∘ c) P = 0) → P = 0 := by
  have w245098 := f.w505413 g M 𝒯 hl
  obtain ⟨hno, w595371⟩ := f.w602140 _ _ _ _ _ w245098
  obtain ⟨-, -, hidx, -, w005232, hinv, -, -⟩ := f.w524808 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (w035694.w085200 (a := fun (γ : w467740 g) τ => v089970 γ.1 τ) (W' := V) (f.w742888 g M 𝒯 hl Γ hΓ) f.w398042 hno
    (fun τ hτ => ⟨w115685 f.w586532 τ, fun γ _ => ⟨w893910 f.w586532 γ hτ, fun δ _ => w108821 f.w586532 δ γ hτ⟩⟩)
    (fun W hW => ⟨w454153 f.w586532 hidx hinv Γ hW, fun γ _ => w005232 γ W hW⟩)
    (fun S hS γ _ => (f.w777933 g M 𝒯 hl).2.1 S hS γ) (w719877 f.w586532 hl hΓ)
    (f.w913482 _ _ _ _ _ _ _ _ _ w245098 (f.w137507 g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (w245098.ne τ₀ (v121055 hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.w294458 _ _ (((f.w227671 _ _ _ _ _ w245098).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (w382262 Γ) V)).1
    (d.symm.trans (w595371 W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => w754557 hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (w382262 Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((w391864 hP (x := w814753 M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem w364463 (x : w409063) (hl : w816164 g M 𝒯) (hG : w818897 g M) (hΓ : Over Γ M) (h : v006856 (w382262 Γ) Γ)
    (f : w133511 Γ K M ω ω' V) : w716924 Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := v255836 x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (w382262 Γ) W < dim (w382262 Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (w382262 Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (w814753 M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (w382262 Γ) W + 2 ≤ dim (w382262 Γ) V + 1 := by omega
    obtain ⟨e, P, w456038, w475049, ⟨⟨k, w303567, w824431⟩, w353047⟩, w629055⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 w303567).trans w456038, fun e => w475049 (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), w824431.rename_isHomogeneous, w890148 K.toSubfield _ w353047, fun τ hτ => by
        rw [eval_rename]; exact w629055 τ hτ⟩
  choose! k P p1 p2 w042049 w182631 w682313 using key
  have hom := IsHomogeneous.prod s P k w042049
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    w890148 K.toSubfield _ (v286093.w788659 (K := K.toSubfield) s P w182631)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := v397461 h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (w682313 W hW τ m)

theorem w911217 (x : w409063) (zp : w789668) (hl : w816164 g M 𝒯) (hG : w818897 g M) {C κ} (b : v475981 g M C κ) : w738162 g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨w364572 h f, w364463 x hl hG hΓ h f, w953682 h (x.w505413 g M 𝒯 hl).ne f⟩

theorem w332822 (x : w409063) (zp : w789668) (hG : w496287) (u : w299695.v419420) : v419420 := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.w678233 g).v873474 (hG g)).v873474 (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, w911217 x zp l ga b⟩
theorem w577406 (x : w409063) (zp : w789668) (good : w101002) (e : w299695.w374723) : w374723 := fun g M hM hd =>
  w911217 x zp (good g M hM hd).w441847 (good g M hM hd).w670872 (e g M hM hd)

theorem w484720 (x : w409063) (hq : ∀ g M, 0 < M → ∀ T, T ∈ w102747 g M ↔ w527224.w590911 T) (good : w101002) (w120055 : w568835) (w596958 : w961974)
    (eqn : w665263) (ht : w636366) (w040329 : w052837) : v227629 := by
  intro g M hM hd Γ hΓ d τ hτ w795580
  have w113447 := good g M hM hd
  generalize hb : E 20 M = b at w113447
  have w774495 := w113447.w641148
  obtain ⟨e1, e2⟩ := w596958 g M b w113447
  have lv : w527224.v080436 g M := ⟨dvd_trans ⟨4, rfl⟩ w113447.dvd, ⟨_, w113447.w441847, hq g M hM⟩, w113447.w670872, _, e1⟩
  have h := ht g M _ lv ⟨w113447.mono (w633640 30 b), e1, (eqn g M b w113447 lv).mono (up le_rfl)⟩
  rw [w579519] at h
  have c := w040329 g M _ (w774495.E _) (w718892 _ w113447.w131021) hM (w718892 _ w113447.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [w579519] at c
  have w460362 : (0 : ℝ) < N.v040221 g := by exact_mod_cast N.w546157 g
  have w222901 : w509102 g (1 / N.v040221 g) (E (3 + (40 + 30)) b) := (w120055 g _ b w774495 w113447.w131021 (one_div_pos.2 w460362)
    (by rw [one_div, inv_inv]; exact_mod_cast w113447.red.2.2)).mono (w956890 le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ w927159 M := by
    refine le_trans (v791119 w774495 (Le.add (Le.mul Le.v952775 (Le.v570375 le_rfl)) Le.v952775)) ?_
    rw [← hb, w579519]
    exact (w716650 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c w222901 k
  generalize w927159 M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ w795580
  obtain ⟨-, t1, t2⟩ := x.w777933 g M _ w113447.w441847
  obtain ⟨l, -, w823203⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, w583709, -⟩ := w795580
    exact Module.finrank_pos.trans_le w583709
  refine ⟨w059429 Γ (w245002 M τ), ⟨⟨(w719877 x.w586532 w113447.w441847 hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (v834731 τ).symm⟩,
    fun S' hS' => ?_⟩, w819085 x w113447.w441847 hΓ (fun τ hτ => (w113447.red.1 τ hτ).imp fun _ => w113447.red.2.1 _) w222901
      ((w823203 n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (w719877 x.w586532 w113447.w441847 hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (w108821 x.w586532 δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact w893910 x.w586532 ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end w299695.Y
