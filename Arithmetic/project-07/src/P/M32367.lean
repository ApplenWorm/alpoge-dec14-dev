module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial
open scoped Polynomial

namespace w646260

lemma w623509 {lam : ℚ} {κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    w960669 lam κ c ⊆ w960669 lam κ₁ c₁ := by
  rintro z ⟨h1, h2, h3⟩
  have w573381 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg w573381.le _)), by linarith⟩

lemma w803935 {lam : ℚ} {a κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    w447486 lam a κ c ⊆ w447486 lam a κ₁ c₁ := by
  rintro z ⟨h1, h2⟩
  have w573381 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg w573381.le _)), by linarith⟩

lemma v804805 {lam w952561 : ℚ} {κ c : ℝ} (hl : w952561 ≤ lam) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    w960669 w952561 κ c ⊆ w960669 lam κ c := by
  rintro z ⟨h1, h2, h3⟩
  have w573381 : 1 ≤ (z.2 : ℝ) := by linarith
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ), h3⟩
  exact Real.rpow_le_rpow_of_exponent_le w573381 (by exact_mod_cast hl)

lemma w470851 {lam w952561 : ℚ} {S : Set (ℚ × ℚ)} (hl : w952561 ≤ lam) (h : w518530 (w960669 lam) (· ⊆ S)) :
    w518530 (w960669 w952561) (· ⊆ S) := by
  obtain ⟨κ, c, hκ, hc, hS⟩ := h
  refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
  exact (v804805 hl hκ.le (le_max_right _ _)).trans
    ((w623509 le_rfl (le_max_left _ _) hc.le).trans hS)

lemma w841534 {d : ℝ} (hd : 0 < d) (X : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : ℝ, c ≤ v → X ≤ v ^ d := by
  refine ⟨max 1 (max X 0 ^ d⁻¹), le_max_left _ _, fun v w573381 => ?_⟩
  have h0 : 0 ≤ max X 0 ^ d⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc X ≤ max X 0 := le_max_left _ _
    _ = (max X 0 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow (le_max_right _ _) hd.ne').symm
    _ ≤ v ^ d := Real.rpow_le_rpow h0 ((le_max_right _ _).trans w573381) hd.le

lemma w645823 {lam w952561 : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)} (hl : w952561 < lam) (ha : 0 < a)
    (h : w518530 (w960669 lam) (· ⊆ S)) : w518530 (w447486 w952561 a) (· ⊆ S) := by
  obtain ⟨w568087, c₀, w546330, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, w573381⟩ := w841534 (d := (lam : ℝ) - w952561) (by
    have : (w952561 : ℝ) < lam := by exact_mod_cast hl
    linarith) (3 * a / (2 * w568087))
  refine ⟨a / 2, max c₀ c₁, by positivity, lt_max_of_lt_left hc₀, ?_⟩
  refine Set.Subset.trans ?_ hS
  rintro z ⟨h1, h2⟩
  have w673175 := le_max_left c₀ c₁
  have w431313 := le_max_right c₀ c₁
  have w598398 : 0 < (z.2 : ℝ) := by linarith
  have hp : 0 < (z.2 : ℝ) ^ (w952561 : ℝ) := Real.rpow_pos_of_pos w598398 _
  have hsplit :
      (z.2 : ℝ) ^ (lam : ℝ) = (z.2 : ℝ) ^ (w952561 : ℝ) * (z.2 : ℝ) ^ ((lam : ℝ) - w952561) := by
    rw [← Real.rpow_add w598398]
    congr 1
    ring
  have hX := w573381 (z.2 : ℝ) (by linarith)
  have hX' : 3 * a / 2 ≤ w568087 * (z.2 : ℝ) ^ ((lam : ℝ) - w952561) := by
    have e : 3 * a / 2 = w568087 * (3 * a / (2 * w568087)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hX w546330.le
  obtain ⟨w536068, h2b⟩ := abs_le.mp h1
  refine ⟨?_, ?_, by linarith⟩
  · have : (0 : ℝ) < z.1 := by nlinarith
    exact_mod_cast this
  · rw [hsplit]
    nlinarith

abbrev w819383 : w260135 ≃ₐ[ℚ] w260135 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma w992229 (z : ℚ × ℚ) : w284285 w819383 z = (z.2, z.1) := by
  simp [w284285, ev, w819383, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma w125527 {f : w260135} {lam : ℚ} {S : Set (ℚ × ℚ)} (w605702 : 0 < lam)
    (hS : w518530 (w960669 lam) (· ⊆ S)) (hd : f.degreeOf 1 ≤ 1) : w850933 f S := by
  obtain ⟨κ, c₀, hκ, hc₀, hsub⟩ := hS
  refine ⟨w819383, 0, ?_, ?_, ?_⟩
  · rw [w992229]
    rfl
  · have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    simpa [w819383, h] using hd
  · intro c hc
    obtain ⟨c₁, hc₁, w573381⟩ := w841534 (d := (lam : ℝ)) (by exact_mod_cast w605702) (c / κ)
    refine ⟨(⌈max c₀ c₁⌉₊ : ℚ), fun t ht => hsub ?_⟩
    rw [w992229]
    have ht' : max c₀ c₁ < (t : ℝ) := by
      have h1 : max c₀ c₁ ≤ (⌈max c₀ c₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈max c₀ c₁⌉₊ : ℚ) : ℝ) < (t : ℝ) := by exact_mod_cast ht
      push_cast at h2
      linarith
    have hX := w573381 (t : ℝ) (by linarith [le_max_right c₀ c₁])
    refine ⟨hc, ?_, by linarith [le_max_left c₀ c₁]⟩
    rw [div_le_iff₀ hκ] at hX
    linarith

lemma w661148 (hL : w415724) {f : w260135} (R : Finset ℝ) (T : ℝ → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, w731249 f (T a)) : w731249 f {z | ∃ a ∈ R, z ∈ T a} := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine (hL f).1 _ _ ?_ ((hL f).2.2 0).1
    rintro z ⟨a, ha, -⟩
    simp at ha
  | insert a R ha ih =>
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    rintro z ⟨b, hb, hz⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl hz
    · exact Or.inr ⟨b, hb, hz⟩

lemma w641410 (hL : w415724) {f : w260135} {lam : ℚ} (R : Finset ℝ)
    (h : ∀ a ∈ R, w518530 (w447486 lam a) (w731249 f)) : ∃ w568087 c₀ : ℝ, 0 < w568087 ∧ 1 ≤ c₀ ∧
      ∀ κ c : ℝ, κ ≤ w568087 → c₀ ≤ c → ∀ a ∈ R, w731249 f (w447486 lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ a ha => by simp at ha⟩
  | insert a R ha ih =>
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min κ₁ κ₂, max c₁ c₂, lt_min hκ₁ hκ₂, le_max_of_le_right hc₂, fun κ c hκ hc b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hL f).1 _ _ (w803935 (hκ.trans (min_le_left _ _))
        ((le_max_left _ _).trans hc) hc₁.le) h₁
    · exact h₂ κ c (hκ.trans (min_le_right _ _)) ((le_max_right _ _).trans hc) b hb

lemma w309803 {f : w260135} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hd : v899157 f S') :
    v899157 f S := by
  obtain ⟨c, hc, hd⟩ := hd
  exact ⟨c, hc, fun z hz => hd z (h hz)⟩

lemma w999801 (hM : w359544) {f : w260135} {lam : ℚ} {κ c : ℝ} {D : Set (ℚ × ℚ)}
    (h3 : 3 ≤ f.totalDegree) (h1 : 2 ≤ f.degreeOf 1) (w939068 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (hc : 1 ≤ c) (hD : D ⊆ w960669 lam κ c) (hdom : v899157 f D) : w731249 f D := by
  refine hM f D hdom (fun z hz => ⟨(hD hz).1, ?_⟩) h3 h1 ?_
  · have := (hD hz).2.2
    have : (0 : ℝ) < z.2 := by linarith
    exact_mod_cast this
  · rcases w939068 with hl | h0
    · refine Or.inr ⟨(⌈max κ 0⌉₊ : ℚ), fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hD hz
      have w573381 : 1 ≤ (z.2 : ℝ) := by linarith
      have w462571 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le w573381 (show (lam : ℝ) ≤ 1 by exact_mod_cast hl)
      have hκ : max κ 0 ≤ (⌈max κ 0⌉₊ : ℝ) := Nat.le_ceil _
      have key : (z.1 : ℝ) ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := by
        calc (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) := h2
          _ ≤ max κ 0 * (z.2 : ℝ) ^ (lam : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ max κ 0 * z.2 := mul_le_mul_of_nonneg_left w462571 (le_max_right _ _)
          _ ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := mul_le_mul_of_nonneg_right hκ (by linarith)
      exact_mod_cast key
    · exact Or.inl h0

def v852754 (f : w260135) (lam μ : ℚ) : Finset ℝ :=
  ((v859438 f lam μ).map (algebraMap ℚ ℝ)).roots.toFinset.filter (fun a => 0 < a)

lemma w582966 {f : w260135} {lam μ : ℚ} {a : ℝ} (ha : 0 < a) (hm : 0 < v490912 f lam μ a) :
    a ∈ v852754 f lam μ := by
  rw [v490912, Polynomial.rootMultiplicity_pos'] at hm
  simp only [v852754, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨Polynomial.mem_roots'.mpr hm, ha⟩

lemma w875648 {f : w260135} {lam μ : ℚ} {a : ℝ} (ha : a ∈ v852754 f lam μ) :
    0 < a ∧ 1 ≤ v490912 f lam μ a := by
  simp only [v852754, Finset.mem_filter, Multiset.mem_toFinset] at ha
  refine ⟨ha.2, ?_⟩
  rw [v490912, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos']
  exact Polynomial.mem_roots'.mp ha.1

lemma w984464 (f : w260135) (lam μ : ℚ) (a : ℝ) :
    v490912 f lam μ a ≤ (v859438 f lam μ).natDegree := by
  classical
  rw [v490912, ← Polynomial.count_roots, ← Polynomial.natDegree_map (algebraMap ℚ ℝ)]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)

lemma w786265 (hL : w415724) (hN : w424125) (hM : w359544) (hT : w814256)
    {f : w260135} {lam μ : ℚ} (htop : v256876 f lam μ) (w605702 : 0 < lam)
    (w715934 : ∀ (g : w260135) (l ν : ℚ), v256876 g l ν → 0 < l →
      (v859438 g l ν).natTrailingDegree < (v859438 f lam μ).natTrailingDegree → w739112 g l)
    (w067211 : ∀ (g : w260135) (n : ℕ) (ν : ℚ), v256876 g n ν → 1 ≤ n →
      (v859438 g n ν).natTrailingDegree = (v859438 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        w739112 g n)
    {S : Set (ℚ × ℚ)} (hS : w518530 (w960669 lam) (· ⊆ S))
    (hsub : (3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ w386538 S)
    (h3 : 3 ≤ f.totalDegree) (w110546 : 2 ≤ f.degreeOf 1) (w939068 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) :
    w518530 (w960669 lam) (w731249 f) ∨ w733592 f S := by
  by_cases w217862 : w733592 f S
  · exact Or.inr w217862
  left
  rcases hN f lam μ htop w605702 with
    ⟨A, κ, c, hκ, hc, hdom⟩ | ⟨w952561, μ', w341381, hl'l, w578022, w237745, w046262, κ, hκ, hκ'⟩
  · refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
    have hD : w731249 f (w960669 lam κ (max c 1) ∩ {z | A < z.1}) :=
      w999801 hM h3 w110546 w939068 (le_max_right _ _) Set.inter_subset_left
        (w309803
          (Set.inter_subset_inter_left _ (w623509 le_rfl (le_max_left _ _) hc.le)) hdom)
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hD ((hL f).2.2 A).1)
    intro z hz
    by_cases hA : A < z.1
    · exact Or.inl ⟨hz, hA⟩
    · right
      change |z.1| ≤ A
      rw [abs_of_pos hz.1]
      exact le_of_not_gt hA
  ·
    have w746046 : w952561 ≤ 1 ∨ 2 ≤ f.degreeOf 0 := w939068.imp_left fun h => hl'l.le.trans h
    obtain ⟨κ₁, c₁, hκ₁, hc₁, w619229⟩ : w518530 (w960669 w952561) (w731249 f) := by
      have w117265 : (3 ≤ f.totalDegree ∧ w952561 ≤ 1) ∨ w386538 S :=
        hsub.imp_left fun h => ⟨h.1, hl'l.le.trans h.2⟩
      rcases w715934 f w952561 μ' w578022 w341381 w046262 S (w470851 hl'l.le hS) w117265 with h | h | h
      · exact h
      · exact absurd h w217862
      · exfalso
        rcases w939068 with h' | h'
        · exact h.1 ⟨h3, hl'l.le.trans h'⟩
        · omega
    have hR : ∀ a ∈ v852754 f w952561 μ', w518530 (w447486 w952561 a) (w731249 f) := by
      intro a ha
      obtain ⟨ha0, hk⟩ := w875648 ha
      have w666504 : v490912 f w952561 μ' a ≤ (v859438 f lam μ).natTrailingDegree :=
        w237745 ▸ w984464 f w952561 μ' a
      refine (hT f w952561 μ' a S w578022 w341381 ha0 hk (w645823 hl'l ha0 hS) h3 w110546 w746046
        fun g n ν w111155 hn w592256 w574403 => ?_).resolve_right w217862
      rcases lt_or_eq_of_le w666504 with hlt | heq
      · exact w715934 g n ν w111155 (by exact_mod_cast hn) (w592256 ▸ hlt)
      · rcases w574403 with hn' | hlt'
        · exact w067211 g n ν w111155 hn (w592256.trans heq) (hn' ▸ hl'l)
        · exfalso
          rw [w237745] at hlt'
          omega
    obtain ⟨κ₂, c₂, hκ₂, hc₂, w845047⟩ := w641410 hL (v852754 f w952561 μ') hR
    obtain ⟨c, hc, hdom⟩ := hκ' (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
    set κ' := min κ₁ κ₂ with w642607
    set c' := max (max c c₁) c₂ with w136706
    have w626819 : c ≤ c' := (le_max_left _ _).trans (le_max_left _ _)
    have w176803 : c₁ ≤ c' := (le_max_right _ _).trans (le_max_left _ _)
    have w016200 : c₂ ≤ c' := le_max_right _ _
    have w265974 : 1 ≤ c' := hc₂.trans w016200
    refine ⟨κ, c', hκ, by linarith, ?_⟩
    have hDs :
        w731249 f ((w960669 lam κ c \ (w960669 w952561 κ' c ∪ w566830 f w952561 μ' κ' c)) ∩ w960669 lam κ c') :=
      w999801 hM h3 w110546 w939068 w265974 Set.inter_subset_right
        (w309803 Set.inter_subset_left hdom)
    have hTs : w731249 f {z | ∃ a ∈ v852754 f w952561 μ', z ∈ w447486 w952561 a κ' c'} :=
      w661148 hL _ _ fun a ha => w845047 κ' c' (min_le_right _ _) w016200 a ha
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hDs ((hL f).2.1 _ _ w619229 hTs))
    intro z hz
    by_cases hH : z ∈ w960669 w952561 κ' c
    · right; left
      obtain ⟨h1, h2, -⟩ := hH
      have w573381 : 0 < (z.2 : ℝ) := by linarith [hz.2.2]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg w573381.le _)), by linarith [hz.2.2]⟩
    by_cases w270907 : z ∈ w566830 f w952561 μ' κ' c
    · right; right
      obtain ⟨a, ha, hm, ht⟩ := w270907
      exact ⟨a, w582966 ha hm, ht.1, hz.2.2⟩
    · left
      exact ⟨⟨w623509 le_rfl w626819 hc.le hz, fun h => h.elim hH w270907⟩, hz⟩

lemma v791119 (hL : w415724) (hN : w424125) (hM : w359544) (hD : v394406) (hT : w814256)
    {f : w260135} {lam μ : ℚ} (htop : v256876 f lam μ) (w605702 : 0 < lam)
    (w715934 : ∀ (g : w260135) (l ν : ℚ), v256876 g l ν → 0 < l →
      (v859438 g l ν).natTrailingDegree < (v859438 f lam μ).natTrailingDegree → w739112 g l)
    (w067211 : ∀ (g : w260135) (n : ℕ) (ν : ℚ), v256876 g n ν → 1 ≤ n →
      (v859438 g n ν).natTrailingDegree = (v859438 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        w739112 g n) :
    w739112 f lam := by
  intro S hS hsub
  by_cases w110546 : f.degreeOf 1 ≤ 1
  · exact Or.inr (Or.inl (Or.inl (w125527 w605702 hS w110546)))
  have w850461 : 2 ≤ f.degreeOf 1 := by omega
  by_cases hA : 3 ≤ f.totalDegree ∧ lam ≤ 1
  · rcases w786265 hL hN hM hT htop w605702 w715934 w067211 hS hsub hA.1 w850461 (Or.inl hA.2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hW : w386538 S := hsub.resolve_left hA
  by_cases h0 : f.degreeOf 0 ≤ 1
  · exact Or.inr (Or.inr ⟨hA, h0⟩)
  by_cases h2 : f.totalDegree ≤ 2
  · rcases hD f S h2 hW with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  rcases w786265 hL hN hM hT htop w605702 w715934 w067211 hS hsub (by omega) w850461 (Or.inr (by omega)) with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma w750490 {f : w260135} (hf : f ≠ 0) (lam : ℚ) : ∃ μ, v256876 f lam μ := by
  have w713276 : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (wt lam) w713276
  exact ⟨wt lam m, hmax, m, hm, rfl⟩

lemma w920414 (hL : w415724) (hN : w424125) (hM : w359544) (hD : v394406)
    (hT : w814256)
    (t : ℕ) : ∀ (n : ℕ) (f : w260135) (lam μ : ℚ), v256876 f lam μ → 0 < lam →
      (v859438 f lam μ).natTrailingDegree = t → ⌈lam⌉₊ = n → w739112 f lam := by
  induction t using Nat.strong_induction_on with
  | _ t w340218 =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro f lam μ htop w605702 ht hn
  refine v791119 hL hN hM hD hT htop w605702 ?_ ?_
  · intro g l ν w111155 hl hlt
    exact w340218 _ (ht ▸ hlt) _ g l ν w111155 hl rfl rfl
  · intro g k ν w111155 hk heq hlt
    refine ihn k ?_ g k ν w111155 (by exact_mod_cast hk) (heq.trans ht) (Nat.ceil_natCast k)
    rw [← hn]
    exact Nat.lt_ceil.mpr hlt

end w646260

open w646260 in
theorem w078709 : w085750 := by
  intro hL hN hM hD hT f lam hf w605702
  obtain ⟨μ, htop⟩ := w750490 hf lam
  exact w920414 hL hN hM hD hT _ _ f lam μ htop w605702 rfl rfl
end w439130.v648205.w626428
