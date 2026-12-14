module
public import P.M20477
public import P.M99128

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix w429977

variable {g : ℕ}

private def v732368 (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ v661921 (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma v732368.v487987 {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : v732368 F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ w989610 g)
    (w118301 : w923933 F m) (w573381 : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    v732368 F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← w573381]; exact w328898 (w461597 hm) _ x
  refine ⟨fun j hj => ?_, by rw [← w573381]; exact hprim.v487987 m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := w118301.v162730 (Sum.elim a c) hj
    rw [w573381] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def v105761 (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ w989610 g ∧ w923933 F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def w313714 (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma w816171 {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    w313714 p f' = w313714 p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma w709005 {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    w313714 p f' < w313714 p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma w898622 (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma w691511 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → w313714 p c = n₂ →
      (c p).natAbs = n₃ → w313714 p a = n₄ → v732368 F p a c → v105761 F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ w784620 =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ w856979 =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have w899680 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ w989610 g →
      w923933 F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (v732368 F p a' c' → v105761 F p a' c') → v105761 F p a c := by
    intro m a' c' hm w118301 w495259 hr
    obtain ⟨h, hh, w152601, w527667⟩ := hr (v732368.v487987 ⟨hs, hprim, hp1, hpa, hpc⟩ hm w118301 w495259)
    exact ⟨h * m, mul_mem hh hm, w152601.mul w118301, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, w495259, w527667]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have w713276 : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne w713276 with hlt | hgt
    · obtain ⟨k, hk⟩ := w898622                       (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p)     : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (w603378 p k) (w303028         hp k) (w269461 p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl    rfl h'
    · obtain ⟨k, hk⟩ := w898622                       (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c     : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (w711642 p k) (w687991         hp k)
        (w964441 p k a c)
        fun h' => w784620 _ hlt' _ _ _ rfl (w816171   fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have w966920 := w899680 i (Or.inr hci)
    have w713276 : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne w713276 with hlt | hgt
    · obtain ⟨k, hk⟩ := w898622 (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (w435161 i p k) (w862265 w966920 hp k) (w395005 i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := w898622 (c i) (a p) hap hgt
      have hlt' : w313714 p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          w313714 p c := w709005 hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (w158846 i p k) (w427669 w966920 hp k)
        (w197728 i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have w966920 := w899680 i (Or.inl hai)
    have w713276 : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne w713276 with hlt | hgt
    · obtain ⟨k, hk⟩ := w898622 (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (w122715 p i k (Ne.symm hip))
        (w233767 hp w966920 k _) (by rw [w807233]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := w898622 (a i) (a p) hap hgt
      have hlt' : w313714 p (a + Pi.single i (2 * k * a p)) < w313714 p a :=
        w709005 hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (w122715 i p k hip)
        (w233767 w966920 hp k _) (by rw [w807233]; simp)
        fun h' => w856979 _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, w893699 F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨w714889 p, w707440 p, w554146 hp, ?_⟩
    rw [w593271]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma w410909 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (w158765 : ∀ i, a i % 2 = 0)
    (w009678 : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ w989610 g ∧ w923933 F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with w677583
  have hS : Sᵀ = S := by
    rw [w677583, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with w860044
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, w860044, nsmul_eq_mul, Nat.cast_ofNat]
    have := w158765 i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with w177208
  have hS' : S'ᵀ = S' := by
    rw [w177208, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [w677583, w177208, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with w257869
  have hd : d p = 0 := by simp [w257869, he, hcp]
  have w223204 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, w223204]; abel
  have hU : w823174 2 (1 + vecMulVec e d) := w703798.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := w009678 y hy
      simp [w257869, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [w677583, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨v518422 _ _ hUV * w236866 S hS,
    mul_mem (w617500 _ _ _ hU) (w785002 _ S' _ hS' hS2), ?_, ?_, ?_⟩
  · intro j hj
    have w070888 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [w257869, he, (hs j hj).2, Ne.symm w070888]
    have w334761 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [w677583, he, w070888, Ne.symm w070888, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, w650039]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, w334761,
        w650039]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm w070888, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, w650039]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, hSc, w650039]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, w257869, hcp, Pi.single_apply]

private lemma w823174.w274111 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : w823174 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := w703798.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma w132385 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : w923933 F γ) (w884442 : w823174 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ w989610 g ∧ w923933 F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with w573381
  have w401429 : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, w573381, w338132,
      w850176 γ j (hγ j hj).1, w036190 γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : v661921 (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, w573381]
    refine v661921.v487987 (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  have hadm : v732368 F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨w401429, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := w884442.w274111 (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, w573381, w338132]
      omega
    · have h0 := w884442.w274111 (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, w573381, w338132]
      omega
    · have h0 := w884442.w274111 (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, w573381, w338132]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := w691511 F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← w573381, hv₁]
  have w789391 : w923933 F δ := hF₁.mul hγ
  have hδ2 : w823174 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact w394581 (w461597 hh₁) w884442
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have w221939 : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, w139345,
      w850176 δ j (w789391 j hj).1, w036190 δ j (w789391 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, w139345, w850176 δ p hδ₁]
    simp [J]
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.w274111 (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, w139345]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.w274111 (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, w139345]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := w410909 F p hp _ _ w221939 hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma w096723 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, w923933 F γ → w823174 2 γ.1 →
      γ ∈ w989610 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
    have w591162 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [w338132, w149172] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [w139345, w719511] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [w591162]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ w884442
    obtain ⟨h, hh, w152601, h₁, h₂⟩ :=
      w132385 _ p (Finset.mem_insert_self p F) γ hγ w884442
    have hF : w923933 F (h * γ) := by
      intro j hj
      by_cases w070888 : j = p
      · subst w070888; exact ⟨h₁, h₂⟩
      · exact (w152601.mul hγ) j (by simp [w070888, hj])
    have hc : w823174 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact w394581 (w461597 hh) w884442
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem w211002 : w874094 := by
  intro g γ hγ h2
  exact w403777 (γ := ⟨γ, hγ⟩)
    (w096723 Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end w439130.w611278
