module

public import P.M61491
public import P.M31838

public section

namespace w387988.w623502

open Module w351061 w387988.w113691 w387988.w295499

private theorem w901094 {α : Type*} {S : Set α} {k : ℕ}
    (h : (k : ℕ∞) ≤ S.encard) : ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : Nat.card T = k := by
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, hT]
  have : Finite T := hfin
  let g : Fin k ≃ T := (finCongr hcard.symm).trans (Finite.equivFin T).symm
  exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i => hTS (g i).2⟩

variable {K : Type} [Field K]

private theorem w688147 {a b c z : K} (hab : a ≠ b) (hac : a ≠ c) (hzb : z ≠ b)
    (w100591 : z ≠ c) : v629579 a b c z ≠ 0 := by
  rw [v629579]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hzb))
    (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 w100591))

variable [NumberField K]

private theorem w702850 {x y p q r J C : ℝ} (w513829 : 1 ≤ J) (hC : 0 ≤ C)
    (hx : x ≤ y + 4 * (1 + p + q + r)) (hp : p ≤ J) (hq : q ≤ J) (hr : r ≤ J)
    (hy : y ≤ (x + J) / 68 + C) : x + J ≤ 2 * C + 34 * J ∧ y ≤ J / 2 + 2 * C := by
  have h : x + J ≤ 2 * C + 34 * J := by linarith
  exact ⟨h, by linarith⟩

private def w878547 (S : Set K) (M J : ℕ) : Prop :=
  1 ≤ J ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ e : Fin M → K, w757361 e ∧
    (∀ i, e i ∈ v629579 a b c '' (S \ {c})) ∧ ∀ i, ht (e i) ≤ J

private theorem w908804 (hCF : w675080) (σ : K ≃ₐ[ℚ] K) {S : Set K} {M : ℕ}
    (hS : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard) : ∃ J, w878547 S M J := by
  obtain ⟨f, hf, w296595⟩ := w901094 hS
  have w713276 {p q : Fin (M + 3)} (h : p.val ≠ q.val) : f p ≠ f q :=
    fun hpq => h (congrArg Fin.val (hf hpq))
  set a := f (Fin.natAdd M 0)
  set b := f (Fin.natAdd M 1)
  set c := f (Fin.natAdd M 2)
  have hab : a ≠ b := w713276 (by simp)
  have hac : a ≠ c := w713276 (by simp)
  have hbc : b ≠ c := w713276 (by simp)
  have hwb (i : Fin M) : f (Fin.castAdd 3 i) ≠ b := w713276 (by simp; omega)
  have hwc (i : Fin M) : f (Fin.castAdd 3 i) ≠ c := w713276 (by simp; omega)
  obtain ⟨hinj, -, -, -⟩ := hCF K σ S a b c hab hac hbc
  set e : Fin M → K := fun i => v629579 a b c (f (Fin.castAdd 3 i))
  refine ⟨⌈∑ i, ht (e i)⌉₊ + 1, Nat.le_add_left _ _, a, w296595 _, b, w296595 _, c, w296595 _, hab, hac, hbc,
    e, ⟨fun i j h => Fin.castAdd_injective _ _ (hf (hinj (Set.mem_compl_singleton_iff.2 (hwc i))
      (Set.mem_compl_singleton_iff.2 (hwc j)) h)), fun i => w688147 hab hac (hwb i) (hwc i)⟩,
    fun i => ⟨_, Set.mem_sdiff_singleton.2 ⟨w296595 _, hwc i⟩, rfl⟩, fun i => ?_⟩
  calc ht (e i) ≤ ∑ j, ht (e j) :=
        Finset.single_le_sum (fun j _ => w552000 (e j)) (Finset.mem_univ i)
    _ ≤ ⌈∑ j, ht (e j)⌉₊ := Nat.le_ceil _
    _ ≤ ((⌈∑ j, ht (e j)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _

theorem w365550 : w955678 := by
  intro w618489 hCF w415848 B M n R C w875129 K _ _ σ S hK hS hB hN
  classical
  have hM3 : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard := by
    refine le_trans ?_ hN.le
    rw [w666636]
    exact_mod_cast (by generalize R + M ^ 4 + w532846 (138 * C + 136) = x; omega :
      M + 3 ≤ R + M ^ 4 + w532846 (138 * C + 136) + M + 3)
  have hex := w908804 hCF σ hM3
  obtain ⟨hJ1, a, ha, b, hb, c, hc, hab, hac, hbc, e, he, w944894, w039821⟩ := Nat.find_spec hex
  set J := Nat.find hex with w094489
  obtain ⟨-, w451795, w090212, w794032⟩ := hCF K σ S a b c hab hac hbc
  have w123336 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  obtain ⟨P, hP0, w773064, hX⟩ := w875129 K σ _ e J hK (w090212 ha hb hc hS) (w794032 B hB) he w944894 w123336 w039821
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, w773064, ?_⟩
  set S' := v629579 a b c '' (S \ {c}) with hS'
  let T : Fin M × Fin M × Fin M → Set K := fun t => {z ∈ S' | (∀ i, z ≠ e i) ∧ t.1 ≠ t.2.1 ∧
    t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ht (v629579 (e t.1) (e t.2.1) (e t.2.2) z) ≤ (ht z + J) / 68 + C}
  have hsub : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ⊆
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧
        j ≠ l ∧ ht (v629579 (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C)} ∪ ⋃ t, T t := by
    rintro z ⟨w055033, w138866⟩
    by_cases h : (∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ht (v629579 (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C
    · obtain ⟨w629826, i, j, l, hij, w425870, hjl, hχ⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨(i, j, l), w055033, w629826, hij, w425870, hjl, hχ⟩)
    · exact Or.inl ⟨w055033, w138866, h⟩
  have w167635 : ∀ t, ∀ z ∈ T t, ht z + J ≤ 2 * C + 34 * J ∧
      ht (v629579 (e t.1) (e t.2.1) (e t.2.2) z) ≤ J / 2 + 2 * C := by
    rintro ⟨i, j, l⟩ z ⟨-, w629826, hij, w425870, hjl, hχ⟩
    exact w702850 w123336 w819175
      (w618489 K _ _ _ z (he.1.ne hij) (he.1.ne w425870) (he.1.ne hjl) (w629826 l)) (w039821 i) (w039821 j) (w039821 l) hχ
  have hU : (⋃ t, T t).encard ≤ ((M ^ 4 : ℕ) : ℕ∞) + (w532846 (138 * C + 136) : ℕ∞) := by
    by_cases h1 : ∃ t, (M : ℕ∞) ≤ (T t).encard
    · refine le_add_left ?_
      obtain ⟨⟨i, j, l⟩, w463283⟩ := h1
      obtain ⟨f, hf, w860469⟩ := w901094 w463283
      obtain ⟨-, -, hij, w425870, hjl, -⟩ := w860469 ⟨0, i.pos⟩
      obtain ⟨a', ha', hai⟩ := w944894 i
      obtain ⟨b', hb', hbj⟩ := w944894 j
      obtain ⟨c', hc', w005232⟩ := w944894 l
      rw [Set.mem_sdiff_singleton] at ha' hb' hc'
      obtain ⟨hinj, -, -, -⟩ :=
        hCF K σ S (e i) (e j) (e l) (he.1.ne hij) (he.1.ne w425870) (he.1.ne hjl)
      have hJ' : w878547 S M ⌈(J : ℝ) / 2 + 2 * C⌉₊ := by
        refine ⟨Nat.ceil_pos.2 (by linarith), a', ha'.1, b', hb'.1, c', hc'.1,
          fun h => he.1.ne hij (by rw [← hai, ← hbj, h]),
          fun h => he.1.ne w425870 (by rw [← hai, ← w005232, h]),
          fun h => he.1.ne hjl (by rw [← hbj, ← w005232, h]),
          fun m => v629579 (e i) (e j) (e l) (f m),
          ⟨fun m m' h => hf (hinj (Set.mem_compl_singleton_iff.2 ((w860469 m).2.1 l))
            (Set.mem_compl_singleton_iff.2 ((w860469 m').2.1 l)) h),
            fun m => w688147 (he.1.ne hij) (he.1.ne w425870) ((w860469 m).2.1 j) ((w860469 m).2.1 l)⟩,
          fun m => ?_, fun m => (w167635 (i, j, l) (f m) (w860469 m)).2.trans (Nat.le_ceil _)⟩
        obtain ⟨w, hw, w554065⟩ := (w860469 m).1
        rw [Set.mem_sdiff_singleton] at hw
        have w452267 : w ≠ c' := fun h => (w860469 m).2.1 l (by rw [← w554065, ← w005232, h])
        refine ⟨w, Set.mem_sdiff_singleton.2 ⟨hw.1, w452267⟩, ?_⟩
        change v629579 a' b' c' w = v629579 (e i) (e j) (e l) (f m)
        rw [← hai, ← hbj, ← w005232, ← w554065]
        exact (w451795 a' b' c' w ha'.2 hb'.2 hc'.2 hw.2).symm
      have w303204 : (J : ℝ) < J / 2 + 2 * C + 1 :=
        (Nat.cast_le.2 (Nat.find_min' hex hJ')).trans_lt (Nat.ceil_lt_add_one (by positivity))
      have w117265 : ⋃ t, T t ⊆ {z : K | ht z ≤ ((138 * C + 136 : ℕ) : ℝ)} := by
        intro z hz
        obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hz
        have := (w167635 t z hzt).1
        simp only [Set.mem_ofPred_eq]
        push_cast
        linarith
      exact (Set.encard_le_encard w117265).trans (w415848 _ K hK)
    · push Not at h1
      refine le_add_right ?_
      calc (⋃ t, T t).encard ≤ ∑ t, (T t).encard := Set.encard_iUnion_le_of_fintype T
        _ ≤ ∑ _t : Fin M × Fin M × Fin M, (M : ℕ∞) := Finset.sum_le_sum fun t _ => (h1 t).le
        _ = ((M ^ 4 : ℕ) : ℕ∞) := by simp; ring
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (R : ℕ∞) + (((M ^ 4 : ℕ) : ℕ∞) + (w532846 (138 * C + 136) : ℕ∞)) :=
      add_le_add hX hU
    _ ≤ w666636 M R C := by
      rw [w666636]
      exact_mod_cast (by generalize M ^ 4 = x; generalize w532846 _ = y; omega :
        R + (M ^ 4 + w532846 (138 * C + 136)) ≤
          R + M ^ 4 + w532846 (138 * C + 136) + M + 3)

end w387988.w623502
