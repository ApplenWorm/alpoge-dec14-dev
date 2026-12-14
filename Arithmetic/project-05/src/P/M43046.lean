module
public import P.M85490

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix Function

namespace w292368

variable {K : Type} [Field K] {n k m : ℕ}

def w998040 (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def w051822 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((w998040 h).symm i)

theorem w192590 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    w051822 h f g (w998040 h (Sum.inl a)) = f a := by
  simp [w051822]

theorem w372285 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    w051822 h f g (w998040 h (Sum.inr a)) = g a := by
  simp [w051822]

theorem w296926 {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    w051822 h f (update g j x) = update (w051822 h f g) (w998040 h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (w998040 h).surjective i
  rcases t with a | a
  · rw [w192590, update_of_ne (by simp), w192590]
  · rw [w372285]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), w372285]

theorem w412633 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (w051822 h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (w998040 h).surjective i
  obtain ⟨y, rfl⟩ := (w998040 h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [w192590, w372285] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem w332446 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (w051822 h f g) := fun hinj =>
  Sum.inl_ne_inr ((w998040 h).injective (hinj (by rw [w192590, w372285, hab])))

theorem w226173 (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, w713276⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq w713276 (by funext l; simp [hij])

theorem w129236 {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def w043494 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (w051822 h w v)).det

theorem w178675 [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    w043494 h w (update v j x) =
      (updateRow (Matrix.of (w051822 h w v)) (w998040 h (Sum.inr j)) x).det := by
  rw [w043494, w296926]
  rfl

def w390568 (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := w043494 h w v
  map_update_add' v j x y := by
    rw [w178675, w178675, w178675, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [w178675, w178675, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j w573381 hij := by
    refine det_zero_of_row_eq (i := w998040 h (Sum.inr i)) (j := w998040 h (Sum.inr j))
      (by simpa using hij) ?_
    show w051822 h w v _ = w051822 h w v _
    rw [w372285, w372285, w573381]

theorem w258061 (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    w043494 h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ w051822 h α β)).det := by
  unfold w043494
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (w998040 h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, w192590, w372285]

theorem w559064 (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    w043494 h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [w258061]
  exact w226173 u (w332446 h a b hab)

theorem w655876 (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : w043494 h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [w258061]
  exact w129236 hu (w412633 h hα hβ hαβ)

theorem w189665 {s : ℕ} (I : Fin (n.choose s)) : Injective (w988794 n s I) := by
  unfold w988794
  exact (Finset.orderEmbOfFin _ _).injective

theorem w034518 {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (w988794 n s I) = ↑((w637225 n s).symm I).1 := by
  unfold w988794
  exact Finset.range_orderEmbOfFin _ _

theorem w809488 {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, w988794 n s I c ∈ Set.range (w988794 n s J)) : I = J := by
  have hsub : ((w637225 n s).symm I).1 ⊆ ((w637225 n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (w988794 n s I) := by
      rw [w034518]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [w034518] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((w637225 n s).symm I).2, ((w637225 n s).symm J).2])
  exact (w637225 n s).symm.injective (Subtype.ext heq)

theorem w769796 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = w988794 n m I (σ c) := by
  classical
  let S : w276674 n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (w988794 n m (w637225 n m S)) = Set.range b := by
    rw [w034518, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, w988794 n m (w637225 n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (w988794 n m (w637225 n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ w645331 using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← w645331 c, ← w645331 c', hcc])
  exact ⟨w637225 n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (w645331 c).symm⟩

theorem w333454 (I : Fin (n.choose m)) :
    v633096 (fun c => (Pi.single (w988794 n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases w513829 : J = I
  · subst w513829
    have h1 : (Matrix.of fun a b => (Pi.single (w988794 n m J b) (1 : K) : Fin n → K)
        (w988794 n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (w189665 J).eq_iff, hab, Ne.symm hab]
    simp only [v633096, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne w513829]
    obtain ⟨c, hc⟩ : ∃ c, w988794 n m I c ∉ Set.range (w988794 n m J) := by
      by_contra hcon
      push Not at hcon
      exact w513829 (w809488 hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def w130839 (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => w043494 h w fun a => Pi.single (w988794 n m J a) 1

def w320879 (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (w988794 n m I))

theorem w885406 (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    w320879 I v = v633096 v I := by
  rw [v633096, ← det_transpose]
  rfl

theorem w481976 {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem w785963 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    w130839 h w ⬝ᵥ v633096 v = w043494 h w v := by
  classical
  have key : (∑ I, w130839 h w I • w320879 I) = w390568 h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := w769796 hb
    have w573381 : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (w988794 n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [w573381, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [w481976]
    simp only [AlternatingMap.smul_apply, w885406, w333454, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have w573381 := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [w481976, AlternatingMap.smul_apply, w885406, smul_eq_mul] at w573381
  exact w573381

def w032939 (h : k + m = n) : w276674 n m ≃ w276674 n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def w475623 (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (w637225 n m).symm.trans ((w032939 h).trans (w637225 n k))

theorem w254929 (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (w988794 n k (w475623 h J)) = (Set.range (w988794 n m J))ᶜ := by
  rw [w034518, w034518]
  simp [w475623, w032939]

theorem w631725 (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ w130839 h w J = ε * v633096 w (w475623 h J) := by
  classical
  have hdisj : ∀ a b, w988794 n k (w475623 h J) a ≠ w988794 n m J b := by
    intro a b hab
    have h1 : w988794 n k (w475623 h J) a ∈ (Set.range (w988794 n m J))ᶜ := by
      rw [← w254929 h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (w051822 h (w988794 n k (w475623 h J)) (w988794 n m J)) :=
    w412633 h (w189665 _) (w189665 _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (w051822 h w fun a => Pi.single (w988794 n m J a) 1)
  have w465220 : (M.submatrix id τ).submatrix (w998040 h) (w998040 h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (w988794 n k (w475623 h J) b))
        (Matrix.of fun a b => w a (w988794 n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, w192590]
    · simp [M, τ, w192590, w372285]
    · simp [M, τ, w192590, w372285, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, w372285]
      · simp [M, τ, w372285, Pi.single_apply, (w189665 J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have w557112 : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = v633096 w (w475623 h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (w998040 h), w465220, det_fromBlocks_zero₂₁,
      det_one, mul_one, v633096, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← w557112, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem w747298 {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    v818239 (fun i => ε i * x (c i)) = v818239 x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, w467041 w (fun i => ε i * x (c i)) = w467041 w x := by
    intro w
    unfold w467041
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, w369295 v (fun i => ε i * x (c i)) = w369295 v x := by
    intro v
    unfold w369295
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [v818239, w126728, h1, h2]

end Height

theorem w189367 (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have w428092 : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, w428092, Nat.card_Ico]

theorem w343371 (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : w276674 n m => v633096 fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => w130839 h (fun a => u ((w032939 h S).1.orderEmbOfFin
    (w032939 h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, w785963,
    smul_eq_mul] at hφ
  have w234599 : ∀ x, x ∈ (w032939 h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (w655876 h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (w234599 _).mp
      (Finset.orderEmbOfFin_mem (w032939 h S).1 (w032939 h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have w038255 : t ∈ Set.range ((w032939 h S).1.orderEmbOfFin (w032939 h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((w234599 t).mpr htS)
    have w342257 : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := w038255
    obtain ⟨b, hb⟩ := w342257
    rw [w559064 h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end w292368

open w292368 in
theorem w316363 : w625130 := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : w276674 n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, w189367 n k⟩, rfl⟩
  let P : Finset (w276674 n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ w513829
      rw [w513829, hJ₀, Finset.mem_filter] at hi
      omega
    · intro w713276
      by_contra hcon
      push Not at hcon
      refine w713276 (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have w562577 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨w130839 h (w209229 u k hk.le),
    fun c => v633096 fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have w713276 := w655876 h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply w713276
    have hd := w785963 h (w209229 u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using w631725 h (w209229 u k hk.le)
    rw [show w130839 h (w209229 u k hk.le) =
      fun J => ε J * v633096 (w209229 u k hk.le) (w475623 h J) from funext hξ]
    exact w747298 (w475623 h) ε hε _
  ·
    exact (w343371 h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (w785963 h _ _).trans ?_
    obtain ⟨i, w028466, hik⟩ := w562577 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr w028466
    obtain ⟨b, hb⟩ := hi
    exact w559064 h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, w562577 c, rfl⟩

end w439130.v447140.v804606
