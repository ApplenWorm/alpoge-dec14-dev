import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

private theorem w086647 {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ w713276 => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases w573381 : v i' i = 0
      · simp [w573381]
      · rw [ih (c i') (hi ▸ ho i i' w713276 w573381) i' rfl, zero_mul]

private theorem w378641 {A : v166225} {r : ℕ} (s : Fin r → A.v129527) (T : Finset (Fin r))
    (P : A.w682678) : w999350 P fun I I' : {I // I ⊆ T} => w733528 s I.1 I'.1 := by
  refine w086647 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' w713276 w573381 => ?_)
  · simp [Matrix.of_apply, w733528]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact w573381 (by simp only [Matrix.of_apply, w733528, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => w713276 (Subtype.ext h)⟩)

private def w752479 (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm

private def w703168 {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩

private theorem w337516 {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (w703168 a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [w703168, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩,
        Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩

private def w050890 {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (w337516 ha)

private theorem w041493 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (w513829 : a ∉ J) :
    w733528 s I (insert a J) = s a * w733528 s I J := by
  unfold w733528
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => w513829 (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]

private theorem w824002 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (w513829 : a ∉ J) :
    w733528 s (insert a I) (insert a J) = w733528 s I J := by
  simp only [w733528, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem w513829]

private theorem w242780 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (w513829 : a ∉ J) : w733528 s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => w513829 (h (Finset.mem_insert_self a I))
  simp only [w733528, h, ↓reduceIte]

private theorem w769775 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    w733528 s (w050890 ha β).1 (w050890 ha l).1 = w025540 Sum.inl Sum.inr (fun _ => s a)
      (w286084 (fun I I' : {I // I ⊆ T} => w733528 s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => w733528 s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [w050890, Equiv.ofBijective_apply, w025540]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [w703168, w286084, w041493 s (hI I) (hI J),
      w824002 s (hI I) (hI J), w242780 s (hI J)]

private theorem w119355 (hB : w777329) {A : v166225} {n : ℕ} {L : w140411 A n}
    (hU : L.v502187) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.v129527} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.w564828 z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.v129527} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.w564828 z' w' o' D c := by
  classical
  unfold w140411.w564828 at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : w308158 (n := n) o' = fun q => w308158 o (f.symm q.1, q.2) :=
      funext fun q => by simp only [w308158, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]

private theorem v106699 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith

private theorem w587554 (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (v106699 t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega

private theorem w413167 {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le,
      ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) =
        ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 :=
        Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) =
          ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := v106699 T.card j
      omega

private theorem w464122 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (w413167 S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))

private theorem w789089 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]

private theorem v708517 {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega

private theorem w071357 {A : v166225} {n : ℕ} {L : w140411 A n} (hU : L.v502187) {H T : ℝ}
    {G : w535074 A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : w077896 L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.w883062.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h

private theorem w673071 {A : v166225} {n : ℕ} {L : w140411 A n} (hU : L.v502187) {H T : ℝ}
    {G : w535074 A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : w077896 L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have w011666 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have w859713 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right w859713 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w011666 (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have w504689 := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast w071357 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith

private theorem w625004 {A : v166225} {n : ℕ} {L : w140411 A n} (hU : L.v502187) {H T : ℝ}
    {G : w535074 A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : w077896 L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold w582376
    push_cast
    ring
  rw [e]
  exact w673071 hU hF h

private theorem w702850 {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (w513829 : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (w513829 l) (Nat.cast_nonneg _)

private theorem w330905 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (w513829 : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) w513829
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith

theorem w738974 : w812379 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have w632629 : 0 ≤ L.J := by
    have := (w673071 hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (w752479 G.r).sum_comp]
      simp [w752479, w582376]
    rw [hc, hD]
    exact w119355 hB hU (w752479 G.r) (w752479 G.r) h1
      (fun _ => by simp [w752479, w582376])
      (fun _ _ => by simp [w752479, w733528]) fun _ => by simp [w752479]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => w733528 G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => w378641 G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set w922789 := fun I : {I // I ⊆ S} =>
        w582376 (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with w663348
      set w910328 := fun I : {I // I ⊆ S} =>
        w582376 (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with w153730
      set w623820 := fun I I' : {I // I ⊆ S} => w733528 G.s I.1 I'.1 with w945463
      set w531197 := fun I : {I // I ⊆ S} => k + 1 - I.1.card with w375411
      set w448801 := fun I : {I // I ⊆ S} => k - I.1.card with w937838
      set w093249 := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * w922789 I with hDX
      set w957154 := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * w910328 I with w060523
      set w766565 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with w562137
      set w234395 := (c₀ + 3) * (S.card + 1) ^ k - 3 with w797787
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := v708517 hU.w883062.2.1 hP1 hF.count.2
      have w324854 : ∑ I, w531197 I ≤ n * (G.r + 1) ^ n := w464122 S (k + 1) (by omega) hj
      have hsY : ∑ I, w448801 I ≤ n * (G.r + 1) ^ n := w464122 S k (by omega) (by omega)
      have w715728 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have w395747 : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have w590028 : w766565 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have w752910 : w234395 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ w395747)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [w789089]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have w291209 := hF.count.1
      have w745496 : ∀ I, L.x ≤ w922789 I ∧ w922789 I ≤ L.J := fun I =>
        w625004 hU hF (by have := Finset.card_le_card I.2; omega)
      have w414431 : ∀ I, L.x ≤ w910328 I ∧ w910328 I ≤ L.J := fun I =>
        w625004 hU hF (by have := Finset.card_le_card I.2; omega)
      have w422288 : 0 ≤ w093249 ∧ w093249 ≤ L.J * ((∑ I, w531197 I : ℕ) : ℝ) :=
        w702850 w531197 w922789 L.J (fun I => hx0.trans (w745496 I).1) fun I => (w745496 I).2
      have w986249 : 0 ≤ w957154 ∧ w957154 ≤ L.J * ((∑ I, w448801 I : ℕ) : ℝ) :=
        w702850 w448801 w910328 L.J (fun I => hx0.trans (w414431 I).1) fun I => (w414431 I).2
      have w355998 : ((∑ I, w531197 I : ℕ) : ℝ) + ((∑ I, w448801 I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, w531197 I + ∑ I, w448801 I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : w093249 + w957154 ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have w126757 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have w416294 : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at w126757
      have w034648 : L.v364617 (Sum.elim w922789 w910328) (w308158 (Sum.elim w531197 w448801))
          (L.S.κ * (w093249 + w957154) + ((w766565 + w234395 + 1 : ℕ) : ℝ) * L.w630835) (w766565 + w234395) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (w745496 I).1
          · exact (w414431 I).1
        · have h := (hO L.S (Sum.elim w531197 w448801) (by rintro (I | I) <;> simp [w375411, w937838] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, w531197 I + ∑ I, w448801 I ≤ L.U by omega)
        · unfold w140411.w630835 w140411.top
          have hc : ((w766565 + w234395 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show w766565 + w234395 + 1 ≤ L.U by omega)
          exact w330905 hU.lam.2.2 w632629 w416294 (add_nonneg w422288.1 w986249.1) hD hc
            (by push_cast; linarith)
        · omega
      have w105017 := ((hSB L hU w922789 w623820 w531197 w093249 w766565).2 hX).2.2.2.2.2 w910328 w623820 w448801 w957154 w234395 w034648 hY
      have w106278 : L.w111917 (Sum.elim w922789 w910328) (Sum.elim w531197 w448801) (w093249 + w957154) (w766565 + w234395 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (w745496 I).1
          · exact (w414431 I).1
        · rintro (I | I) <;> simp [w375411, w937838] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg w422288.1 w986249.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) w632629
          push_cast at hD this
          nlinarith
        · omega
      have hPl : w561867 (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim w531197 w448801) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, w375411, w937838]; omega⟩
      have w975856 : L.w492574 (Sum.elim w922789 w910328) (w286084 w623820 w623820) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU w922789 w910328 w623820 w623820 id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (w910328 l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (w910328 l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (w922789 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [w663348, w153730, w582376]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [v489398, w945463, mul_comm]⟩
      have hlh : w168457 (G.s a) ≤ G.ℓ := by
        unfold w168457
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.w671160 a)
      have w594193 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (w673071 hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have w928600 := hSp L hU (Sum.elim w922789 w910328) (w286084 w623820 w623820) (Sum.elim w531197 w448801) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (w093249 + w957154) (w766565 + w234395 + 2) w106278 hPl w975856 (by linarith) w594193
        (fun v w573381 => G.off a v (by exact_mod_cast w573381)) w105017
      have hmono := ((hSB L hU _ _ _ _ _).2 w928600).1 (w093249 + w957154)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (w587554 c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (w050890 ha l).1 =
          Sum.elim w922789 w910328 l := by
        rintro (I | I)
        · rfl
        · simp only [w050890, Equiv.ofBijective_apply, w703168, Sum.elim_inr, w153730,
            w582376, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (w050890 ha β).1.card = Sum.elim w531197 w448801 β := by
        rintro (I | I)
        · rfl
        · simp only [w050890, Equiv.ofBijective_apply, w703168, Sum.elim_inr, w937838, hI]
          omega
      have w432260 : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = w093249 + w957154 := by
        rw [← (w050890 ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [w432260]
      exact w119355 hB hU (w050890 ha) (w050890 ha) hmono hz
        (fun β l => w769775 G.s ha β l) ho

end w439130.w906888.w682013.v992012
