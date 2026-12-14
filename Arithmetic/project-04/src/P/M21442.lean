import P.M24136
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace w955610.w288298
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ν : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k] [Fintype ν]

theorem w182827 (S : w911996 k) {y : S.ι → Ω} (hy : w828026 S y) : w182549 y S.F S.d :=
  ⟨lt_of_lt_of_le two_pos S.two_le, S.w169362, fun _ _ _ _ O hO hz => w358306 S (w892993 S hy hz) O hO⟩

theorem w648494 (S T : w911996 k) (hd : T.d = S.d) {y : S.ι → Ω} {q : T.ι → Ω} (hy : w828026 S y) (hq : w828026 T q) {m : ℕ}
    (hs : w476351 k (S.v987712 y) (T.v987712 q) = w476351 k y q) (hr : v343061 q ⊆ adjoin k (v343061 y ∪ v343061 (T.v987712 q)))
    (hm : v159054 (adjoin k (v343061 q)) (v343061 y) = m)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] (y' : S.ι → K) (q' : T.ι → K), w476351 k y q ≤ w001567 k (Sum.elim y' q') → q' ≠ 0 →
      v159054 (adjoin k (v343061 q')) (v343061 y') ≤ m) :
    ∃ (Q : Quot S) (q' : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = w476351 k y q' ∧ w828026 Q.T q' ∧ v343061 q' = v343061 q ∧
      Set.range q' = Set.range q := by
  obtain ⟨K, _, _, _, _, _, t, ht⟩ := w599980 k Ω
  have hg := w820311 (k := k) ht y q
  set Y : S.ι → K := t 0 • (algebraMap Ω K ∘ y)
  set Q : T.ι → K := t 1 • (algebraMap Ω K ∘ q)
  have hy0 := w177934 S hy
  have w190203 := w177934 T hq
  have hY : S.v893965 Y := by
    unfold w593071.v893965
    rw [← w509478 S hy q, ← hg]
    ext P
    simp [w001567, aeval_rename]
  have hQ : T.v893965 Q := by
    unfold w593071.v893965
    rw [← w396999 T hq y, ← hg]
    ext P
    simp [w001567, aeval_rename]
  have w307765 : Q ≠ 0 := w177934 T fun m P _ => by rw [← hQ]; rfl
  obtain ⟨h1, h2⟩ := w261369 S T hd hs hr hg
  have w592256 : v159054 k (Set.range (Sum.elim Y Q)) = v159054 k (v343061 y ∪ v343061 q) + 2 := by
    rw [D.w911380, hg, w901255 hy0 w190203]
  have hn := w528335 S hy
  have hn' := w528335 T hq
  obtain ⟨h3, h4⟩ := w617698 S T hd hY hQ.ge w307765 (h1.trans hg.symm) h2 (by
    rw [w592256, w654514, ← hn, add_assoc, add_assoc, one_add_one_eq_two]
    gcongr
    exact le_add_self)
  have hdim : T.n + m = S.n := by
    rw [w592256, Set.union_comm, w654514, hm] at h3
    have : ((T.n + m + 1 : ℕ) : Cardinal) = (S.n + 1 : ℕ) := by
      push_cast
      rw [← h3, ← hn']
      ring
    have := Nat.cast_injective this
    omega
  refine ⟨{ T := T, b := 1, m := m, b_pos := one_pos, deg := by rw [pow_one, hd], dim := hdim, D := w476351 k y q
            prime := w198309 y q, left := w509478 S hy q, right := w396999 T hq y, scale := w602414 y q
            trdeg := by rw [← hg, ← D.w911380, h3]
            step := fun _ _ _ _ _ h => w261369 S T hd hs hr h
            w069986 := fun _ _ _ _ y' q' hy' h => ?_
            fibre := hf }, q, rfl, rfl, rfl, hq, rfl, rfl⟩
  rw [← hg]
  refine w162238 S T hY hQ.ge (fun Y' hY' he => ?_) hy' (h1.trans_le h)
  obtain ⟨φ, a, b⟩ := w015142 S hY.ge _ h4 hY' he
  exact ⟨φ, a, funext fun i => b _ (subset_adjoin _ _ ⟨i, rfl⟩)⟩

theorem w103469 (φ : Ω ≃ₐ[k] Ω) {s : Set Ω} (h : v207062 k (φ '' s) = v207062 k s) (a : Ω) : φ a ∈ v207062 k s ↔ a ∈ v207062 k s := by
  rw [← w694755 (φ : Ω →ₐ[k] Ω) s a]
  exact (show φ a ∈ v207062 k (φ '' s) ↔ _ by rw [h]).symm

theorem w380333 (Ψ : IntermediateField k Ω) {ι : Type} [Fintype ι] (y : ι → Ω) {t : Ω} (ht : t ≠ 0) :
    w301972 Ψ y (t • y) ∧ w301972 Ψ (t • y) y :=
  ⟨w256215 y t, by simpa [smul_smul, ht] using w256215 (Ψ := Ψ) (t • y) t⁻¹⟩

theorem w917351.v144756 {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : w917351 Ψ y m C) {α} (h1 : C.coeff α = 1) (φ : Ω ≃ₐ[k] Ω)
    (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) : (∀ β, φ (C.coeff β) = C.coeff β) ↔ w301972 Ψ y (φ ∘ y) ∧ w301972 Ψ (φ ∘ y) y := by
  rw [← h.v453672 (h.map φ hφ) h1 (by simp [coeff_map, h1]), MvPolynomial.ext_iff]
  simp [coeff_map]

omit [IsAlgClosed k] [CharZero k] in
theorem w236472 {s : Set Ω} : s ⊆ v207062 k s := fun _ h => w471765.2 (w351357 (subset_adjoin _ _ h))
omit [IsAlgClosed k] [CharZero k] in
theorem w963870 {s s' : Set Ω} (h : s ⊆ s') : v207062 k s ≤ v207062 k s' := w242535 (h.trans w236472)
theorem w786227 {X : Type} (f : X → X) {s : Set X} (h : ∀ a ∈ s, f a = a) : f '' s = s :=
  (Set.image_congr h).trans (Set.image_id' s)

section
variable {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y y' : ι → Ω} {m : ℕ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
omit [IsAlgClosed k] [CharZero k] in
theorem w917351.congr (h : w917351 Ψ y m C) (h' : w301972 Ψ y y' ∧ w301972 Ψ y' y) : w917351 Ψ y' m C :=
  h.imp fun _ h₀ => ⟨w082046 h₀.1 h'.1 h'.2, h₀.2⟩
theorem w917351.w684590 (h : w917351 Ψ y m C) : w929671 y C := by
  obtain ⟨C₀, h₀, rfl⟩ := h
  haveI : Infinite Ψ := .of_injective _ (algebraMap k Ψ).injective
  exact (w473388 h₀ (w243244 h₀)).1 fun _ _ _ h => h
omit [IsAlgClosed k] [CharZero k] in
theorem w917351.v509008 (h : w917351 Ψ y m C) (α) : C.coeff α ∈ Ψ := by
  obtain ⟨C₀, _, rfl⟩ := h
  rw [coeff_map]
  exact (C₀.coeff α).2
theorem w917351.w489503 {e : ν → (Fin (m + 1) × ι →₀ ℕ)} {c : ν → Ω} (h : w917351 Ψ y m (v489398 e c)) (he : e.Injective)
    (h1 : ∃ i, c i = 1) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    (∀ i, φ (c i) = c i) ↔ w301972 Ψ y (φ ∘ y) ∧ w301972 Ψ (φ ∘ y) y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, b⟩ := w808496 he c
  rw [← h.v144756 ((a i).trans hi) φ hφ]
  refine ⟨fun H β => ?_, fun H j => by simpa [a] using H (e j)⟩
  by_cases hβ : β ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hβ
    rw [a, H]
  · rw [b β hβ, map_zero]
end

theorem v537254 [IsAlgClosed Ω] (S : w911996 k) {y : S.ι → Ω} (hy : w828026 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.v987712 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hc : ∀ i, τ (c i) ∈ v207062 k (Set.range c)) (hm : v159054 (v207062 k (Set.range c)) (v343061 y) = m)
    (hC : w917351 (v207062 k (Set.range c)) y m (v489398 e c)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = w476351 k y q ∧ w828026 Q.T q ∧
      adjoin k (v343061 q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have w386654 : v207062 k (τ '' Set.range c) = v207062 k (Set.range c) :=
    w612246 (Set.finite_range c) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hc i) (w099437 (τ : Ω →ₐ[k] Ω) _).ge
  have hC' : w917351 (v207062 k (Set.range c)) (S.v987712 y) m (v489398 e (τ ∘ c)) := by
    have := hC.map τ (w103469 τ w386654)
    rw [w096168, hτ] at this
    exact this.congr (w380333 _ _ hl).symm
  have w860464 : ∃ i, (τ ∘ c) i = 1 := h1.imp fun i hi => by simp [hi]
  have hmem : ∀ i, c i ∈ adjoin k (Set.range c) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have a1 : ∀ i, τ (c i) ∈ adjoin k (Set.range c) := fun i => by
    refine w985020 _ (w471765.1 (hc i)) fun φ hφ => ?_
    have hs := w103469 φ (congrArg (v207062 k) (w786227 φ fun a (ha : a ∈ Set.range c) => hφ a (subset_adjoin _ _ ha)))
    obtain ⟨p, p'⟩ := (hC.w489503 he h1 φ hs).1 fun i => hφ _ (hmem i)
    have e1 : S.v987712 (φ ∘ y) = φ ∘ S.v987712 y := w169061 S (φ : Ω →ₐ[k] Ω) y
    exact (hC'.w489503 he w860464 φ hs).2 (e1 ▸ ⟨w628753 _ S.w169362 p, w628753 _ S.w169362 p'⟩) i
  have a2 : ∀ i, c i ∈ adjoin k (v343061 y ∪ τ '' Set.range c) := fun i => by
    refine w985020 _ (w471765.1 (w963870 Set.subset_union_right (w386654 ▸ w236472 ⟨i, rfl⟩))) fun φ hφ => ?_
    have hs := w103469 φ (congrArg (v207062 k)
      (w786227 φ fun a (ha : a ∈ τ '' Set.range c) => hφ a (subset_adjoin _ _ (.inr ha))))
    rw [w386654] at hs
    obtain ⟨t, ht, e1⟩ := w847507 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (subset_adjoin _ _ (.inl ha))
    have e2 : φ ∘ y = t • y := e1
    exact (hC.w489503 he h1 φ hs).2 (e2 ▸ w380333 _ _ ht) i
  have w795580 : (v489398 e (τ ∘ c)).totalDegree = (v489398 e c).totalDegree := by
    have := w096168 (τ : Ω →+* Ω) e c
    simp only [RingHom.coe_coe] at this
    rw [← this, totalDegree, totalDegree, support_map_of_injective _ τ.injective]
  obtain ⟨α, g, hα, hg, hg0, hp⟩ := w829496 _ (w182827 S hy) hm hC hC' w795580
  simp only [w990823 _ he] at hp
  obtain ⟨n, g', hn, hg', w229887, w573381⟩ := w972500 _ (w471765.1 hg) hg0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h1
  have hp' : ∀ O : ValuationSubring Ω, Over k O →
      w874281 O ((τ : Ω →ₐ[k] Ω) ∘ c) ^ (α * n) = w874281 O c ^ (α * n * S.d) * O.valuation g' := fun O hO => by
    rw [w573381 O fun φ hφ => ?_, pow_mul, mul_right_comm, pow_mul _ _ n, ← mul_pow, ← hp O hO]
    · rfl
    have h2 := (w017372 (φ : Ω →+* Ω) O _ _ _ _ _).1 (hp _ fun a => by
      simpa [ValuationSubring.mem_comap] using hO a)
    have e1 : (φ : Ω →+* Ω) ∘ τ ∘ c = τ ∘ c := funext fun i => hφ _ (a1 i)
    have e2 : (φ : Ω →+* Ω) ∘ c = c := funext fun i => hφ _ (hmem i)
    rw [e1, e2, hp O hO] at h2
    obtain ⟨j, hj, hj'⟩ := w602593 O hc0
    exact (mul_left_cancel₀ (pow_ne_zero _ (by rw [hj']; simpa using hj)) h2).symm
  obtain ⟨T, q, r, t, hd, hq, hqm, hqa, ht, w710847, w217862, w008990⟩ :=
    w986002 (τ : Ω →ₐ[k] Ω) c h1 a1 hg' w229887 (Nat.mul_pos hα hn) S.two_le hp'
  obtain ⟨Q, q', w747348, w583709, w462446, w810668, w623347, w355749⟩ := w648494 S T hd hy hq (m := m)
    (by rw [← w382984 _ _ hl ht, ← hτ, ← w710847]; exact w921021 (τ : Ω →ₐ[k] Ω) y q)
    (by
      have e1 : adjoin k (v343061 (T.v987712 q)) = adjoin k (τ '' Set.range c) := by
        rw [← w949402 _ ht, ← w710847, w564734, ← adjoin_map, hqa, adjoin_map]
        rfl
      refine (subset_adjoin k _).trans ?_
      rw [hqa, adjoin_union, e1, ← adjoin_union, SetLike.coe_subset_coe, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact a2 i)
    (by rw [hqa, ← w936731, hm])
    fun K _ _ y' q' h h0 => w004136 he hC.w684590 w217862 w008990 h h0
  refine ⟨Q, q', w747348, w583709, w462446, w810668, by rw [w623347, hqa], fun i => ?_⟩
  obtain ⟨j, hj⟩ : q' i ∈ Set.range q := w355749 ▸ ⟨i, rfl⟩
  exact hj ▸ hqm j

omit [IsAlgClosed k] [CharZero k] in
theorem w441663 {K σ : Type} [Field K] [Algebra k K] (j : Ω →ₐ[k] K) (y : σ → Ω) : w001567 k (j ∘ y) = w001567 k y := by
  ext P
  have : aeval (j ∘ y) P = j (aeval y P) := (comp_aeval_apply y j P).symm
  simp [w001567, this]
omit [IsAlgClosed k] [CharZero k] in
theorem w701131 {σ : Type} (y : σ → Ω) : adjoin k (v343061 y) ≤ adjoin k (Set.range y) := by
  rw [adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
theorem w917351.v049065 [IsAlgClosed Ω] {ι : Type} [Fintype ι] {s : Set Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : w917351 (v207062 k s) y m C) {α} (h1 : C.coeff α = 1) (E : IntermediateField k Ω)
    (hs : s ⊆ E) (hy : v343061 y ⊆ E) (β) : C.coeff β ∈ E := by
  refine w985020 E ?_ fun φ hφ => ?_
  · have := w471765.1 (w963870 hs (h.v509008 β))
    rwa [adjoin_self] at this
  obtain ⟨t, ht, e1⟩ := w847507 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (hy ha)
  have e2 : φ ∘ y = t • y := e1
  exact (h.v144756 h1 φ (w103469 φ (congrArg (v207062 k) (w786227 φ fun a ha => hφ a (hs ha))))).2 (e2 ▸ w380333 _ _ ht) β

theorem w105633 (S : w911996 k) {y : S.ι → Ω} (hy : S.v893965 y) (φ : S.w397363 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.v987712 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (v343061 y) : Set Ω))
    (hst : ∀ a : S.w397363 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ w001567 k (Sum.elim y q) ∧ v159054 k (s : Set Ω) + 1 = Q.T.n ∧
      v159054 k (v343061 q) + 1 = Q.T.n ∧ ∀ a ∈ v343061 q, IsAlgebraic (adjoin k (s : Set Ω)) a := by
  obtain ⟨K, _, _, _, _, _, -⟩ := w599980 k Ω
  have j : Ω →ₐ[k] K := IsScalarTower.toAlgHom k Ω K
  have hY : S.v893965 (j ∘ y) := (w441663 j y).trans hy
  have w821971 : w828026 S (j ∘ y) := fun m P _ => by rw [← hY]; rfl
  obtain ⟨τ, hτ⟩ := D.v905798 (hY.trans ((S.w906702 hY.ge).2 hY).symm)
  have w041316 : (τ : _ →ₐ[k] _).comp (j.comp (S.w397363 y).val) = j.comp φ := by
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hτ i
    rw [w169061] at this
    exact this.trans (congrArg j (hφ i).symm)
  have hfin : (j '' s).Finite := s.finite_toSet.image _
  have hsy : j '' s ⊆ adjoin k (v343061 (j ∘ y)) := by
    rw [w564734, ← adjoin_map]
    exact Set.image_mono hs
  have w925897 : v207062 k (τ '' (j '' s)) = v207062 k (j '' s) := by
    refine w612246 hfin ?_ (w099437 (τ : K →ₐ[k] K) (j '' s)).ge
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have e1 : τ (j a) = j (φ ⟨a, w701131 y (hs ha)⟩) := AlgHom.congr_fun w041316 ⟨a, w701131 y (hs ha)⟩
    rw [e1]
    exact (w694755 j _ _).2 (w471765.2 (hst _ ha))
  obtain ⟨m, hm⟩ := w365420 (k := v207062 k (j '' s)) (w188053 (j ∘ y))
  obtain ⟨C, α, hC, h1, -⟩ := w917728 (w177934 S w821971) hm
  let c : C.support → K := fun β => C.coeff β
  have w924030 : ∀ β, C.coeff β ∈ adjoin k (v343061 (j ∘ y)) :=
    hC.v049065 h1 _ hsy (subset_adjoin _ _)
  have hcc : ∀ β, C.coeff β ∈ adjoin k (Set.range c) := fun β => by
    by_cases hβ : β ∈ C.support
    · exact subset_adjoin _ _ ⟨⟨β, hβ⟩, rfl⟩
    · rw [notMem_support_iff.1 hβ]
      exact zero_mem _
  have w592256 : v159054 k (j '' s) ≤ v159054 k (Set.range c) := by
    have h2 := w328186 (by rintro rfl; simp at h1) hcc hC.w684590
    have h3 : v159054 k (j '' s ∪ v343061 (j ∘ y)) ≤ v159054 k (Set.range c ∪ v343061 (j ∘ y)) :=
      w913263 ((Set.union_subset (fun a ha => w471765.2 (w351357 (hsy ha))) w236472).trans
        (w963870 Set.subset_union_right))
    rw [w654514, w654514, ← w936731, hm] at h3
    exact (Cardinal.add_nat_le_add_nat_iff m).1 (h3.trans (add_le_add le_rfl h2))
  have hsub : Set.range c ⊆ v207062 k (j '' s) := by
    rintro _ ⟨β, rfl⟩
    exact hC.v509008 _
  have w386654 := w612246 hfin hsub w592256
  obtain ⟨Q, q', w747348, -, w462446, w810668, w623347, w355749⟩ := v537254 S w821971 τ one_ne_zero (by rw [one_smul, hτ]) (m := m)
    (e := fun β : C.support => (β : _ →₀ ℕ)) Subtype.val_injective c ⟨⟨α, mem_support_iff.2 (by simp [h1])⟩, h1⟩
    (fun β => by rw [w386654]; exact (w103469 τ w925897 _).2 (hC.v509008 _)) (by rw [w386654, hm])
    (by rw [w386654, w245500 C _ subset_rfl]; exact hC)
  have hq : ∀ i, ∃ a, j a = q' i := fun i => by
    have : adjoin k (Set.range c) ≤ (adjoin k (v343061 y)).map j := by
      rw [adjoin_map, ← w564734, adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      exact w924030 _
    obtain ⟨a, -, ha⟩ := this (w355749 i)
    exact ⟨a, ha⟩
  choose q hq using hq
  obtain rfl : q' = j ∘ q := (funext hq).symm
  have hn := w528335 Q.T w810668
  have h0 := w177934 Q.T w810668
  refine ⟨Q, q, w747348, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact h0 (funext fun i => by simp)
  · rw [w462446, w921021]
    exact w632463 y q
  · rw [← hn, ← w099437 j, le_antisymm w592256 (w913263 hsub), v159054, v159054, w623347]
  · rw [← hn, w564734, w099437]
  · rw [← w471765, ← w694755 j, ← w386654, w471765, ← w623347]
    exact w351357 (subset_adjoin _ _ (by rw [w564734]; exact ⟨a, ha, rfl⟩))

theorem w887798 [IsAlgClosed Ω] {ι : Type} [Fintype ι] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    v159054 E (v343061 w) = m → (∀ a ∈ E ⊔ adjoin k (v343061 w), IsAlgebraic E a → a ∈ E) →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ (C : MvPolynomial (Fin (m + 1) × ι) Ω) (α : _), C.totalDegree ≤ B ∧ C.coeff α = 1 ∧
        Irreducible C ∧ w929671 w C ∧ ∀ γ, C.coeff γ ∈ E := by
  obtain ⟨B, hB⟩ := w441410 (k := k) (Ω := Ω) (ι := ι) β m
  refine ⟨B, fun E w hw hm w005232 hb => ?_⟩
  obtain ⟨P, p1, p2, w042049, w182631⟩ := hB E w hw hb
  obtain ⟨C, α, hC, h1, hd⟩ := w917728 (Ψ := v207062 k (E : Set Ω)) (m := m) hw (by rw [w936731, adjoin_self, hm])
  refine ⟨C, α, (totalDegree_le_of_dvd_of_isDomain (hd P (fun γ => w236472 (w042049 γ)) w182631) p1).trans p2, h1, ?_, hC.w684590,
    fun γ => w005232 _ (hC.v049065 h1 _ (fun a ha => (le_sup_left : E ≤ _) ha)
      (fun a ha => (le_sup_right : _ ≤ E ⊔ _) (subset_adjoin k _ ha)) γ) ?_⟩
  · obtain ⟨C₀, h₀, rfl⟩ := hC
    exact w143776 h₀.1
  · have := w471765.1 (hC.v509008 γ)
    rwa [adjoin_self] at this

omit [IsAlgClosed k] [CharZero k] in
theorem w823759 {σ : Type} {y : σ → Ω} {i : σ} (h : y i = 1) : v159054 k (Set.range y) = v159054 k (v343061 y) := by
  rw [v159054, v159054, le_antisymm (w701131 y) (adjoin.mono k _ _ ?_)]
  rintro _ ⟨j, rfl⟩
  exact ⟨j, i, by simp [h]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem w665325 {K σ σ' : Type} [Field K] [Algebra k K] {x : σ → Ω} {x' : σ → K} (h : w001567 k x ≤ w001567 k x')
    (f : σ' → MvPolynomial σ k) : w001567 k (fun i => aeval x (f i)) ≤ w001567 k fun i => aeval x' (f i) := fun P hP => by
  have := @h (bind₁ f P)
  simp only [w001567, RingHom.mem_ker, aeval_bind₁] at this hP ⊢
  exact this hP
omit [IsAlgClosed k] [CharZero k] in
theorem w001952 {A : Type} {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → Ω} {E : IntermediateField k Ω} (h : ∀ i, c i ∈ E)
    (α) : (v489398 e c).coeff α ∈ E := by
  by_cases hα : α ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hα
    rw [(w808496 he c).1]
    exact h i
  · rw [(w808496 he c).2 α hα]
    exact zero_mem _

theorem w639892 {A K : Type} [Field K] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K}
    {c' : ν → Ω} (h : ∀ γ, c' γ ≠ 0) : (v489398 e c).totalDegree ≤ (v489398 e c').totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  obtain ⟨γ, rfl⟩ : α ∈ Set.range e := by
    by_contra h0
    exact mem_support_iff.1 hα ((w808496 he c).2 α h0)
  exact mem_support_iff.2 ((w808496 he c').1 γ ▸ h γ)

theorem w581393 [IsAlgClosed Ω] (S : w911996 k) {y : S.ι → Ω} (hy : w828026 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.v987712 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hi : Irreducible (v489398 e c)) (w573381 : w929671 y (v489398 e c))
    (hm : (m : Cardinal) ≤ v159054 (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (v343061 y)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = w476351 k y q ∧ w828026 Q.T q ∧
      adjoin k (v343061 q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hy0 := w177934 S hy
  rw [← w936731] at hm
  have hle : v207062 k (Set.range c) ≤ v207062 k (Set.range c ∪ Set.range (τ ∘ c)) := w963870 Set.subset_union_left
  obtain ⟨hC, hm₁⟩ := w197271 (Ψ := v207062 k (Set.range c)) hy0 hi (w001952 he fun i => w236472 ⟨i, rfl⟩) w573381 (hm.trans (w588051 hle _))
  have e1 : ∀ Ψ : IntermediateField k Ω, v159054 Ψ (v343061 (τ ∘ y)) = v159054 Ψ (v343061 y) := fun Ψ => by
    rw [hτ, w949402 _ hl]
    exact (w759894 Ψ (w182827 S hy) hy0).2
  have e2 : map (τ : Ω →+* Ω) (v489398 e c) = v489398 e (τ ∘ c) := w096168 _ _ _
  obtain ⟨hC', hm₂⟩ := w197271 (Ψ := v207062 k (Set.range c ∪ Set.range (τ ∘ c))) (y := τ ∘ y) (C := v489398 e (τ ∘ c))
    (fun h => hy0 (funext fun i => by simpa using congrFun h i))
    (e2 ▸ (MulEquiv.irreducible_iff (mapEquiv _ τ.toRingEquiv)).2 hi) (w001952 he fun i => w236472 (.inr ⟨i, rfl⟩))
    (e2 ▸ (w815872 (τ : Ω →+* Ω) y _).2 w573381) (by rwa [e1])
  obtain ⟨i, hi1⟩ := h1
  refine v537254 S hy τ hl hτ he c ⟨i, hi1⟩ (fun j => ?_) hm₁ hC
  have := w152232 hle hC' (by rw [e1, hm₁]) hm₂ (α := e i) (by simp [(w808496 he _).1, hi1]) (e j)
  rw [(w808496 he _).1] at this
  exact w242535 (s := v207062 k (Set.range c)) subset_rfl (w471765.2 (by rwa [adjoin_self]))

theorem w355072 [IsAlgClosed Ω] (S : w911996 k) {b : ℕ} (hb : 0 < b) {y : S.ι → Ω} (hy : w828026 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω}
    (hl : l ≠ 0) (hτ : τ ∘ y = l • fun i => aeval y (w530658 S b i)) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)}
    (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1) (hi : Irreducible (v489398 e c)) (w573381 : w929671 y (v489398 e c))
    (hm : (m : Cardinal) ≤ v159054 (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (v343061 y)) :
    ∃ (Q : Quot S) (P : Q.T.ι → MvPolynomial ν k) (i : Q.T.ι), Q.m = m ∧ aeval c (P i) ≠ 0 ∧
      Q.D ≤ w001567 k (Sum.elim y fun j => aeval c (P j)) := by
  obtain ⟨Q, q, -, w583709, w462446, w810668, -, w355749⟩ := w581393 (w446377 S b hb) hy τ hl hτ he c h1 hi w573381 hm
  obtain ⟨P, t, ht, hP⟩ := w953023 w355749
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (w177934 _ w810668)
  have h2 := Q.scale _ _ _ 1 t (w462446.trans_le (w632463 _ _))
  erw [one_smul, hP] at h2
  exact ⟨w776160 S b hb Q, P, i, w583709, fun h0 => mul_ne_zero ht hi ((congrFun hP i).trans h0), h2⟩

section w552296
variable {K : Type} [Field K] [Algebra k K] {S : w911996 k} {v v' : ℕ → S.ι → Ω} {c c' : ℕ → ν → Ω} {s : Set ℕ}
  {y y' : S.ι → K} {a a' : ν → K}
  (w264725 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
    ∀ u ∈ s, aeval (Sum.elim (Sum.elim (v u) (c u)) (Sum.elim (v' u) (c' u))) g = 0)
include w264725
omit [IsAlgClosed k] [CharZero k]

omit [Fintype ν] in
theorem w828956 (P : S.R) : aeval y P = 0 ↔ ∀ u ∈ s, aeval (v u) P = 0 := by
  simpa [aeval_rename, Function.comp_def] using w264725 (rename (Sum.inl ∘ Sum.inl) P)

omit [Fintype ν] in
theorem w135974 (G : S.ι → S.R) (i j : S.ι) (h : ∀ u ∈ s, v' u i * aeval (v u) (G j) = aeval (v u) (G i)) :
    y' i * aeval y (G j) = aeval y (G i) := by
  have := w264725 (X (.inr (.inl i)) * rename (Sum.inl ∘ Sum.inl) (G j) - rename (Sum.inl ∘ Sum.inl) (G i))
  simp only [map_sub, map_mul, aeval_X, aeval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at this
  exact this.2 h

omit [Fintype ν] in
theorem w541485 {i : S.ι} {α : ν} (h : ∀ u ∈ s, v u i = 1 ∧ c u α = 1) : y i = 1 ∧ a α = 1 := by
  have h1 := w264725 (X (.inl (.inl i)) - 1)
  have h2 := w264725 (X (.inl (.inr α)) - 1)
  simp only [map_sub, map_one, aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1 h2
  exact ⟨h1.2 fun u hu => (h u hu).1, h2.2 fun u hu => (h u hu).2⟩

theorem w940169 {A : Type} (e : ν → (A × S.ι →₀ ℕ)) (h : ∀ u ∈ s, w929671 (v u) (v489398 e (c u))) : w929671 y (v489398 e a) := by
  have := (w772117 _ (fun i => X (.inl (.inl i))) (v489398 e fun γ => X (.inl (.inr γ)))).2 fun γ =>
    (w264725 _).2 fun u hu => (w772117 _ _ _).1 (by simpa [w096168, Function.comp_def] using h u hu) γ
  simpa [w096168, Function.comp_def] using this

theorem w998439 {m : Cardinal} (h : ∀ u ∈ s, m ≤ v159054 (adjoin k (Set.range (c u) ∪ Set.range (c' u))) (Set.range (v u))) :
    m ≤ v159054 (adjoin k (Set.range a ∪ Set.range a')) (Set.range y) := by
  obtain ⟨g, hg, H⟩ := w509886 (k := k) (Ω := Ω) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) (Set.range (Sum.inl ∘ Sum.inl))
    (Set.range (Sum.inl ∘ Sum.inr) ∪ Set.range (Sum.inr ∘ Sum.inr))
  have h0 := mt (w264725 g).2 hg
  push Not at h0
  obtain ⟨u, hu, hgu⟩ := h0
  have H' := H _ (fun P hP => (w264725 P).1 hP u hu) hgu
  rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp] at H'
  exact (h u hu).trans H'

omit [Fintype ν] in
theorem w968433 {σ : Type} (P : σ → MvPolynomial ν k) {u} (hu : u ∈ s) :
    w001567 k (Sum.elim y fun j => aeval a (P j)) ≤ w001567 k (Sum.elim (v u) fun j => aeval (c u) (P j)) ∧ w001567 k a ≤ w001567 k (c u) := by
  have h0 : w001567 k _ ≤ w001567 k _ := fun P hP => (w264725 P).1 hP u hu
  refine ⟨?_, by simpa using w665325 h0 fun γ => X (.inl (.inr γ))⟩
  convert w665325 h0 (Sum.elim (fun i => X (.inl (.inl i))) fun j => rename (Sum.inl ∘ Sum.inr) (P j)) using 2 <;>
    ext (a | a) <;> simp [aeval_rename, Function.comp_def]
end w552296

theorem w402487 [IsAlgClosed Ω] (S : w911996 k) (w : ℕ → S.ι → Ω) (hw : ∀ u, S.w662836 (w u) ∧ w u ≠ 0 ∧ S.v987712 (w (u + 1)) = w u)
    (w532567 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → w418408 {u | aeval (w u) P = 0})
    {s : Set ℕ} (hs : ¬ w418408 s) (E : ℕ → IntermediateField k Ω) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective)
    (c : ℕ → ν → Ω) (i₀ : S.ι) (α : ν) (h : ∀ u ∈ s, v159054 (E u) (v343061 (w u)) = m ∧ w u i₀ ≠ 0 ∧ c u α = 1 ∧
      (∀ γ, c u γ ∈ E u ∧ c u γ ≠ 0) ∧ Irreducible (v489398 e (c u)) ∧ w929671 (w u) (v489398 e (c u)))
    (hle : ∀ b, w418408 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ w418408 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ w001567 k (Sum.elim (w u) q) ∧ v343061 q ⊆ E u := by
  obtain ⟨v, w573381⟩ : ∃ v : ℕ → S.ι → Ω, ∀ u, v u = (w u i₀)⁻¹ • w u := ⟨_, fun _ => rfl⟩
  obtain ⟨b, s', K, _, _, _, z, z', hb, hs', hz, w217862, hnl⟩ :=
    w591694 (k := k) (fun u => Sum.elim (v u) (c u)) hs _ hle
  obtain ⟨y, a, rfl⟩ : ∃ y a, z = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  obtain ⟨y', a', rfl⟩ : ∃ y a, z' = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  have w264725 : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
      ∀ u ∈ s', aeval (Sum.elim (Sum.elim (v (u + b)) (c (u + b))) (Sum.elim (v u) (c u))) g = 0 := fun g =>
    ⟨fun hg u hu => (w217862 u hu).2.2.2 hg, fun hg => by_contra fun h0 => hs' ((hnl g h0).mono fun u hu => ⟨hu, hg u hu⟩)⟩
  have hh := fun u hu => h (u + b) (w217862 u hu).2.1
  have hh' := fun u hu => h u (w217862 u hu).1
  have hwv : ∀ u ∈ s', w (u + b) i₀ • v (u + b) = w (u + b) := fun u hu => by
    rw [w573381, smul_smul, mul_inv_cancel₀ (hh u hu).2.1, one_smul]
  have hv1 : ∀ u ∈ s', v (u + b) i₀ = 1 := fun u hu => by
    rw [w573381]
    exact inv_mul_cancel₀ (hh u hu).2.1
  obtain ⟨u₀, w407711⟩ : s'.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs' (h ▸ w418408.v910795 Set.finite_empty)
  obtain ⟨τ, hτ⟩ := D.v905798 hz
  have w727940 : τ ∘ y = y' := congrArg (· ∘ Sum.inl) hτ
  have w035608 : τ ∘ a = a' := congrArg (· ∘ Sum.inr) hτ
  have hy : w828026 S y := fun n P hP => by
    rw [w828956 w264725]
    refine ⟨fun hI u _ => w573381 _ ▸ w256215 _ _ n P hP ((hw _).1 hI), fun h0 => by_contra fun hI => ?_⟩
    refine hs' (((w667994 _ b).2 (w532567 n P hP hI)).mono fun u hu => ?_)
    have h2 := w256215 (Ψ := k) _ (w (u + b) i₀) n P hP (h0 u hu)
    rwa [hwv u hu] at h2
  have hwb : ∀ n u, S.v987712^[n] (w (u + n)) = w u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, (hw _).2.2, ih]
  have hG : ∀ u i, aeval (v (u + b)) (w530658 S b i) = (w (u + b) i₀)⁻¹ ^ S.d ^ b * w u i := fun u i => by
    rw [w573381, ← hwb b u, ← w202297]
    exact w510739 (w337520 S b i) _ _
  have hl : aeval y (w530658 S b i₀) ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hh u₀ w407711).2.1)) (hh' u₀ w407711).2.1
      ((hG u₀ i₀).symm.trans ((w828956 w264725 _).1 h0 u₀ w407711))
  obtain ⟨w223984, a1⟩ := w541485 w264725 fun u hu => ⟨hv1 u hu, (hh u hu).2.2.1⟩
  have h1 : τ ∘ y = (aeval y (w530658 S b i₀))⁻¹ • fun i => aeval y (w530658 S b i) := by
    rw [w727940]
    funext i
    refine (eq_inv_mul_iff_mul_eq₀ hl).2 ((mul_comm _ _).trans (w135974 w264725 _ i i₀ fun u hu => ?_))
    have := (hh' u hu).2.1
    rw [hG, hG, w573381, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (m : Cardinal) ≤ v159054 (adjoin k (Set.range a ∪ Set.range (τ ∘ a))) (v343061 y) := by
    rw [w035608, ← w823759 w223984]
    refine w998439 w264725 fun u hu => ?_
    rw [w823759 (hv1 u hu), w573381, w949402 _ (inv_ne_zero (hh u hu).2.1), ← (hh u hu).1]
    refine w588051 (adjoin_le_iff.2 ?_) _
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ((hh u hu).2.2.2.1 γ).1
    · exact not_not.1 (fun hn => (w217862 u hu).2.2.1 ⟨(w217862 u hu).1, (w217862 u hu).2.1, hn⟩) ((hh' u hu).2.2.2.1 γ).1
  obtain ⟨Q, P, i, w583709, hi, hD⟩ := w355072 S hb hy τ (inv_ne_zero hl) h1 he a ⟨α, a1⟩
    (w146122 he (w968433 w264725 X w407711).2
      (w639892 he fun γ => ((hh u₀ w407711).2.2.2.1 γ).2) (hh u₀ w407711).2.2.2.2.1)
    (w940169 w264725 e fun u hu => w573381 _ ▸ w924459 (hh u hu).2.2.2.2.2 _) h2
  refine ⟨Q, {n | ∃ u ∈ s', n = u + b ∧ aeval (c n) (P i) ≠ 0}, w583709, ?_, fun h0 => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl, -⟩
    exact (w217862 u hu).2.1
  · refine hs' ((((w667994 _ b).2 h0).v005054 (hnl (rename (Sum.inl ∘ Sum.inr) (P i)) fun h0 =>
      hi ((aeval_rename (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) _).symm.trans h0))).mono fun u hu => ?_)
    by_cases h1 : aeval (c (u + b)) (P i) = 0
    · exact .inr ⟨hu, (aeval_rename _ _ _).trans h1⟩
    · exact .inl ⟨u, hu, rfl, h1⟩
  rintro _ ⟨u, hu, rfl, h1⟩
  refine ⟨fun j => aeval (c (u + b)) (P j), fun h0 => h1 (congrFun h0 i), ?_, ?_⟩
  · have h4 := Q.scale Ω _ _ (w (u + b) i₀) 1 (hD.trans (w968433 w264725 P hu).1)
    rwa [hwv u hu, one_smul] at h4
  · have h2 : ∀ j, aeval (c (u + b)) (P j) ∈ E (u + b) := fun j => by
      rw [w970668 (E (u + b)) (fun γ => ⟨_, ((hh u hu).2.2.2.1 γ).1⟩)]
      exact Subtype.prop _
    rintro _ ⟨j, j', rfl⟩
    exact div_mem (h2 j) (h2 j')

theorem w497078 [IsAlgClosed Ω] (S : w911996 k) (w : ℕ → S.ι → Ω)
    (hw : ∀ u, S.w662836 (w u) ∧ w u ≠ 0 ∧ S.v987712 (w (u + 1)) = w u)
    (w532567 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → w418408 {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ w418408 s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (w592256 : ∀ u ∈ s, v159054 (E u) (v343061 (w u)) = m)
    (w005232 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (v343061 (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, w418408 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ w418408 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ w001567 k (Sum.elim (w u) q) ∧ (∀ a ∈ v343061 q, IsAlgebraic (E u) a) ∧ (S.v893965 (w u) → v343061 q ⊆ E u) := by
  classical
  obtain ⟨B, hB⟩ := w887798 (k := k) (Ω := Ω) (ι := S.ι) β m
  let M := (Finsupp.finite_of_degree_le (σ := Fin (m + 1) × S.ι) B).toFinset
  obtain ⟨⟨t, α, i₀⟩, hs₁⟩ := w836889 (F := M.powerset × M × S.ι) hs (fun u v => w u v.2.2 ≠ 0 ∧
      ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = v.1 ∧ C.coeff v.2.1 = 1 ∧ Irreducible C ∧ w929671 (w u) C ∧
        ∀ γ, C.coeff γ ∈ E u) fun u hu => by
    obtain ⟨C, α, a1, a2, a3, w560602, w531508⟩ := hB (E u) (w u) (hw u).2.1 (w592256 u hu) (w005232 u hu) (hb u hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hw u).2.1
    have hM : C.support ⊆ M := fun γ hγ => by
      simpa [M] using! (le_totalDegree hγ).trans a1
    exact ⟨(⟨C.support, Finset.mem_powerset.2 hM⟩, ⟨α, hM (mem_support_iff.2 (by simp [a2]))⟩, i), hi, C, rfl, a2, a3, w560602, w531508⟩
  set s₁ := {u | u ∈ s ∧ _}
  have hC : ∀ u ∈ s₁, ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = t ∧ C.coeff α = 1 ∧ Irreducible C ∧
      w929671 (w u) C ∧ ∀ γ, C.coeff γ ∈ E u := fun u hu => hu.2.2
  choose! C c1 c2 w915672 w905775 w383179 using hC
  obtain ⟨u₀, w407711⟩ : s₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs₁ (h ▸ w418408.v910795 Set.finite_empty)
  have hα : (α : _ →₀ ℕ) ∈ t.1 := c1 u₀ w407711 ▸ mem_support_iff.2 (by simp [c2 u₀ w407711])
  have hf : ∀ u ∈ s₁, v489398 (fun γ : t.1 => (γ : _ →₀ ℕ)) (fun γ => (C u).coeff γ) = C u := fun u hu =>
    w245500 _ _ (c1 u hu).subset
  obtain ⟨Q, s', w747348, w583709, w462446, w810668⟩ := w402487 S w hw w532567 hs₁ E (e := fun γ : t.1 => (γ : _ →₀ ℕ)) Subtype.val_injective
    (fun u γ => (C u).coeff γ) i₀ ⟨α, hα⟩ (fun u hu => ⟨w592256 u hu.1, hu.2.1, c2 u hu, fun γ => ⟨w383179 u hu _,
      mem_support_iff.1 ((c1 u hu).superset γ.2)⟩, (hf u hu).symm ▸ w915672 u hu, (hf u hu).symm ▸ w905775 u hu⟩)
    fun b => (hle b).mono fun u hu => ⟨hu.1.1, hu.2.1.1, hu.2.2⟩
  refine ⟨Q, s', w747348, fun u hu => (w583709 hu).1, w462446, fun u hu => ?_⟩
  obtain ⟨q, w087246, w105579, w358612⟩ := w810668 u hu
  exact ⟨q, w087246, w105579, fun a ha => w351357 (w358612 ha), fun _ => w358612⟩

end
end w955610.w288298
