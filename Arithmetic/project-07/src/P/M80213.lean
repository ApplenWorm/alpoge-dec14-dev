module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module w439130.V.w972680

private theorem w914967 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b := by
  have := w914967 hG b; nlinarith

private theorem w220548 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (w424165 hG _))

private theorem w968506 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem w587752 {g g' : ℕ} (hg : g ≤ g') {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : v686540 g X y c w) : v686540 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => w968506 hg (hS.size.1 j),
    fun l => w968506 hg (hS.size.2.1 l), fun i => w968506 hg (hS.size.2.2 i)⟩

private theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [v294081.val, hx]

private theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [w557432 z hx, w557432 z hx', w557432 z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]; exact map_one z.φ

private theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]; exact map_zero z.φ

private theorem v422543 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := v939105 z hx hx'
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

private theorem w564911 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : w693344 d u = w850248.w965591 d u := by
  unfold w693344 w850248.w965591
  rw [← Matrix.det_transpose]; rfl


private theorem w258120 {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem w412850 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (w573381 : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := w573381 ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem w687410 (ext : w850248.w469660) (X : v386368) (E : Derivation ℚ X.K X.K)
    (hE : w850248.w186033 X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem w643046 {G : ℕ → ℕ} (hD : w617428 G) {g h : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : v686540 g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, w854558 h y (d (c (j b)))) (w958299 : ∀ i, w854558 h y (d (X.T i))) (x : X.K)
    (hx : w854558 h y x) : w854558 (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : v386368 :=
    { K := X.K, κ := gen (c ∘ j),
      w775708 := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := w412850 _ _ hS.top, s := X.s, T := X.T, basis := w258120 _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : v686540 h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => w968506 (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [w968506 (by omega) (hS.size.1 l), w968506 (by omega) (hS.size.2.1 l)],
        fun i => w968506 (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc w958299 x hx

set_option maxHeartbeats 1000000 in
theorem w144541 : w003817 := by
  intro choice w314268 minor ext G G' hL w727006 hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n w107538 T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have w912953 : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (w424165 hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (w424165 hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (w220548 hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [v511997]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact w968506 h1 (w354289 y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n w107538 T₀ hT
  obtain ⟨w571516, w890316, -⟩ := w727006
  let E : w198150 := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, w854558 h y a → w854558 h y b → w854558 (G h) y (a * b) :=
    fun ha hb => (w571516 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, w854558 h y a → w854558 (G h) y a⁻¹ :=
    fun ha => (w571516 E _ _ _ ha ha).2.2.2.1
  have w557112 : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, w854558 h y (M a b)) → w854558 (G h) y M.det :=
    fun M hc hM => (w890316 E _ _).2 M hc hM
  have w974735 : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → w854558 h y a → w854558 h' y a :=
    fun hh ha => w968506 hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → w854558 h y (0 : X.K) := fun hh => w968506 hh (w568469 y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → w854558 h y (1 : X.K) := fun hh => w968506 hh (w354289 y)
  have c1 := w912953 (g + 2)
  have c2 := w912953 (G (g + 2))
  have w915672 := w912953 (G (G (g + 2)))
  have w905775 := w912953 (G (G (G (g + 2))))
  have w383179 := w912953 (G (G (G (G (g + 2)))))
  have w550517 := w912953 (G (G (G (G (G (g + 2))))))
  have w548892 := w912953 (G (G (G (G (G (G (g + 2)))))))
  have w421463 := w912953 (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : v686540 (g + 2) X y c w := w587752 (by omega) hS
  have w252782 : ∀ i x, w854558 (g + 2) y x → w854558 (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := w914967 hG (g + 2); nlinarith
  have w223827 : ∀ a x, w854558 (G (g + 2)) y x → w854558 (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine w643046 hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have w197245 : ∀ (q : Fin k ⊕ Fin X.s) x, w854558 (g + 2) y x →
      w854558 (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact w223827 q x (w974735 (by omega) hx)
    · exact w974735 (by omega) (w252782 q x hx)
  have w573381 : ∀ a i, w854558 (g + 2) y (ι (u a i)) := fun a i => w974735 (by omega) (hu a i)
  have w023342 : ∀ q a i, w854558 (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (w974735 (by omega) (w197245 q _ (w573381 a i))) (hinv (w974735 (by omega) (w573381 a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have w346771 : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      w854558 (G (G (G (G (G (g + 2)))))) y (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => w557112 _ (by simp; omega) fun i i' => w023342 (.inr i') a (e (B' i))
  have w491845 : ∀ a, w854558 (G (G (G (G (G (g + 2)))))) y (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => w557112 _ (by simp; omega) fun i i' => w023342 i' a (e i)
  have w533221 : ∀ a, w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (w693344 w107538 (u a)) :=
    fun a => by rw [w564911]; exact hcon (u a)
  have w502249 : ∀ a B' B₀, w854558 (G (G (G (G (G (G (G (g + 2)))))))) y
      (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (w974735 (by omega) (w346771 a B')) (hinv (w346771 a B₀))
  have hρ : ∀ a B₀, w854558 (G (G (G (G (G (G (G (g + 2)))))))) y
      (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (w974735 (by omega) (w491845 a)) (hinv (w346771 a B₀))
  have hψs : w854558 (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have w977716 : ψ = w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (w693344 w107538 (u a₀)))⁻¹ := by
      rw [w533221, mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [w977716]; exact hmul (w974735 (by omega) (w491845 a₀)) (hinv (w974735 (by omega) (hlj a₀).2))
  have w462571 : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have w544230 : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, w133511 (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : v294081 X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        w850248.w965591 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ B') /
          w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := w314268 X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' w745764 => w687410 ext X E' w745764)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, w430589, w146114, w773264⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))
      (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => w974735 (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => w502249 a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, w430589, fun x hx => hS.base ▸ w146114 x hx, ?_⟩
    intro _ F _ z hSA hyA w574023 v r hr w970961 hyv
    exact w773264 F z hSA hyA w574023 v r hr w970961 hyv
  choose Sf w430589 w146114 w773264 using w544230
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := w914967 hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) w462571
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (w693344 w107538 (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (w850248.w965591 X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have w279961 : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (w430589 p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have w694113 := Finset.card_union_le S I₀
    have hsq := w914967 hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have w551916 : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have w332441 : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) w551916
    nlinarith
  have w858088 := w912953 (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, w854558 (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact w974735 (by omega) ((w430589 p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact w974735 (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact w974735 (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact w974735 (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact w974735 (by omega) (w346771 p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact w974735 (by omega) (hinv (w346771 p.1 p.2))
  have w495959 : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans w495959, fun x hx => w974735 w495959 (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact w146114 p x hp
  have w920820 : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have w763252 : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have w076482 : ∀ a, ι (w693344 w107538 (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have w934791 : ∀ a B', w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have w612860 : ∀ a B', (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨v422543 z w920820 w763252 hψ, fun v r hr w970961 a => ?_⟩
  have hfne : w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [w533221]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have w333658 : z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := v422543 z (w934791 a B₀) (w612860 a B₀) hB₀
  have hpos : 0 < v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos w333658
  have w207605 : ∀ B', w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (w934791 a B') (w612860 a B₀)
  have hfA : w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [w533221]; exact z.A.mul_mem w920820 (w076482 a)
  have w574023 : w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (w612860 a B₀)
  have hrv : ∀ B', v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') /
      w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, v767216, map_zero]; exact zero_le_one
    · have hmul' : w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) *
          w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀) = w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', v939105 z (w207605 B') (w934791 a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := w773264 (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) w207605 w574023 v r hr
    (fun x hx => w970961 x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have w036682 : z.val ψ * z.val (ι (w693344 w107538 (u a))) =
      z.val (w850248.w965591 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (w850248.w965591 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← v939105 z w920820 (w076482 a), ← v939105 z w574023 (w934791 a B₀), div_mul_cancel₀ _ hB₀, w533221]
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [w564911]; exact w333658
  · rw [w036682, map_mul, w564911]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [w036682, map_mul, w564911]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end w439130.V.w618655.Field
