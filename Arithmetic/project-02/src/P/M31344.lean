import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section w244879

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

def w757547 (n : ℕ) (y : K) : v211053 L K :=
  v211053.v588356 fun P : w877358 L K => -((n : ℤ) * min 0 (P.v121985 y))

theorem w797794 (hC : w325526) {y : K} (hy : y ≠ 0) (n : ℕ) (P : w877358 L K) :
    w757547 n y P = -((n : ℤ) * min 0 (P.v121985 y)) := by
  unfold w757547
  refine v211053.w436091 _ ((hC.w907986 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem w827937 (hC : w325526) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ w169090 L (w757547 n y) ↔ ∀ P : w877358 L K, P.v494659 ((n : ℤ) * min 0 (P.v121985 y)) q := by
  rw [hC.w335429 L K]
  simp only [w797794 hC hy, neg_neg]

theorem w011193 (hC : w325526) {y : K} (hy : y ≠ 0) :
    (v964276 L y).support ⊆ (hC.w907986 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, v432712 hC.w907986 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem w198911 (hC : w325526) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (w757547 n y : v211053 L K).v957260 = n * (v964276 L y).w438562 := by
  have hE : (w757547 n y : v211053 L K).support ⊆ (hC.w907986 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, w797794 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold v211053.v957260 v211053.w438562
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (w011193 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [w797794 hC hy, v432712 hC.w907986 hy]
  rcases le_total (P.v121985 y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem w443304 (hC : w325526) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : w877358 L K, Q.v121985 y < 0 ∧ 1 ≤ (v964276 L y).w438562 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := w735181 hC hy
  have hQ' : Q.v121985 y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold v211053.w438562
  rw [Finsupp.sum_of_support_subset _ (w011193 hC hy0) _ (fun _ _ => by simp)]
  have w692474 : Q ∈ (hC.w907986 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(v964276 L y Q)) := by
        rw [v432712 hC.w907986 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(v964276 L y P))) (fun P _ => le_max_left _ _) w692474

theorem w606871 (hC : w325526) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (w877358 L K)) (hT : ∀ P ∈ T, P.v494659 0 y) (h : w877358 L K → K) (hh : ∀ P : w877358 L K, P.v494659 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.v494659 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : w877358 L K, P.v494659 ((n : ℤ) * min 0 (P.v121985 y)) f := by
  obtain ⟨Q, hQ, -⟩ := w443304 hC hy
  have w869645 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.w803016 L K T Q h (fun _ => 1) w869645
  refine ⟨f, (-(Q.v121985 f)).toNat, hf1, fun n hn P => ?_⟩
  have w159613 : (n : ℤ) * min 0 (P.v121985 y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.v121985 y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.v121985 y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.v121985 f)).toNat ≤ n := hn
      omega
  · by_cases w790002 : P ∈ T
    · have h1 : P.v494659 1 (f - h P) := hf1 P w790002
      have h2 : P.v494659 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.w252861 L K P 0 _ _ (P.w826404 (by norm_num) h1) (hh P)
      exact P.w826404 w159613 h2
    · exact P.w826404 w159613 (hf2 P w790002 hPQ)

theorem w789582 (hC : w325526) (P : w877358 L K) {a a' : K} (ha : P.v494659 0 a) (ha' : P.v494659 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ha ha'

theorem w257690 (hC : w325526) (P : w877358 L K) {a : K} (ha : P.v494659 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.w133803 hC.w041664 c) ha,
    P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]

end w244879

theorem w604209 : w398003 := by
  intro hC w669937 w908336 hRK w686387 hDE w542852 w378007
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f B π hf hB
  haveI := S.pos
  have hK : V.w032377 b := hRK L Ω F b S V hb hV
  have hCK : V.w549041 b f := w686387 L Ω F b S V hb hV f hf
  have hgf : ∀ i, w549286 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => ((w669937 L Ω F b hb (V.v i) f).2 (hgf i)).1
  have hnc : ∀ i (l : L), V.red i f ≠ algebraMap L (S.K i) l := fun i => ((hK.w290733 i f).1 (hgf i)).2
  have w029106 : f ≠ 0 := by
    intro h
    exact hCK.w063401 0 (by simp [h])
  have hfi : v954533 b V.v f⁻¹ := by
    intro w
    constructor
    · intro hw
      have h := ((w669937 L Ω F b hb w f⁻¹).2 hw).2.1
      rw [inv_inv] at h
      exact (hf w).1 h
    · rintro ⟨i, rfl⟩
      exact ((w669937 L Ω F b hb (V.v i) f).2 (hgf i)).2.1
  have w323261 : V.w549041 b f⁻¹ := w686387 L Ω F b S V hb hV f⁻¹ hfi
  have w731994 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have w175044 : ∀ β ∈ B, β.2.v494659 0 (V.red β.1 f) ∧ (π β).2.v494659 0 (V.red (π β).1 f) ∧ π β ∉ B :=
    fun β hβ => ⟨(hB β hβ).1.1, (hB β hβ).1.2.1, (hB β hβ).2⟩
  obtain ⟨n₀, hn₀⟩ := w378007 L S (fun i => V.red i f) B π hnc w175044
  have w036682 : ∀ (n : ℕ) (a : F), a ∈ w169090 Ω (w757547 n f) → (∀ i, V.v i a ≤ 1) →
      a ∈ V.A Ω f ∧ ∀ β : S.w931005, β.2.v494659 ((n : ℤ) * min 0 (β.2.v121985 (V.red β.1 f))) (V.red β.1 a) := by
    intro n a ha hva
    have ha' := (w827937 hC w029106 n a).1 ha
    have hA : a ∈ V.A Ω f := by
      refine ⟨fun x hx => ?_, hva⟩
      rcases hx with h | h
      · exact absurd h w029106
      · have h' := ha' x
        rwa [min_eq_left h, mul_zero] at h'
    refine ⟨hA, fun β => ?_⟩
    have w159613 : (n : ℤ) * min 0 (β.2.v121985 (V.red β.1 f)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
    by_cases hr : V.w799124 f β
    · exact β.2.w826404 w159613 (hCK.reg a hA β hr)
    · have hr' := not_or.1 hr
      have w270027 : V.red β.1 f ≠ 0 := hr'.1
      have hneg : β.2.v121985 (V.red β.1 f) < 0 := by
        have h := hr'.2
        omega
      have hmem : a * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
        refine ⟨fun x hx => ?_, fun i => ?_⟩
        · rcases eq_or_ne a 0 with h0 | h0
          · left
            simp [h0]
          · right
            have hxf : x.v121985 f ≤ 0 := by
              rcases hx with h | h
              · exact absurd (inv_eq_zero.1 h) w029106
              · rw [x.w926864 hC.w633397 w029106] at h
                omega
            have hxa := ha' x
            rw [min_eq_right hxf] at hxa
            rcases hxa with h | h
            · exact absurd h h0
            · rw [hC.w633397 Ω F x a _ h0 (pow_ne_zero _ (inv_ne_zero w029106)),
                x.v182947 hC.w633397 (inv_ne_zero w029106), x.w926864 hC.w633397 w029106]
              linarith
        · rw [map_mul, map_pow, w731994 i, one_pow, mul_one]
          exact hva i
      have w537471 : V.w799124 f⁻¹ β := by
        unfold w815563.w799124
        rw [hK.inv β.1 f (hvf β.1)]
        right
        rw [β.2.w926864 hC.w633397 w270027]
        omega
      have h1 := w323261.reg _ hmem β w537471
      unfold w815563.w799124 at h1
      rw [hV.w574632 β.1 a _ (hva β.1) (by rw [map_pow, w731994, one_pow]),
        hK.pow β.1 _ n (le_of_eq (w731994 β.1)), hK.inv β.1 f (hvf β.1)] at h1
      rcases eq_or_ne (V.red β.1 a) 0 with h0 | h0
      · exact Or.inl h0
      · right
        rcases h1 with h | h
        · exact absurd h (mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero w270027)))
        · rw [hC.w633397 L (S.K β.1) β.2 _ _ h0 (pow_ne_zero _ (inv_ne_zero w270027)),
            β.2.v182947 hC.w633397 (inv_ne_zero w270027), β.2.w926864 hC.w633397 w270027] at h
          rw [min_eq_right hneg.le]
          linarith
  have hd := hDE L Ω F b S V hb hV f hf
  have w493687 : ∀ n : ℕ, v885827 b (w223440 V.v) (w169090 Ω (w757547 n f)) := fun n =>
    w908336 L Ω F b hb f S.ι V.v (hC.w438562 Ω F f hCK.w063401).1 hf _ (hC.w581873 Ω F _)
  obtain ⟨_, _, w110546⟩ := w443304 hC hCK.w063401
  have hW : ∀ n : ℕ, 2 * w236986 Ω F ≤ n →
      (finrank Ω (w169090 Ω (w757547 n f)) : ℤ) = n * (v964276 Ω f).w438562 + 1 - w236986 Ω F := by
    intro n hn
    have hg' : (2 * w236986 Ω F : ℤ) ≤ n := by exact_mod_cast hn
    have w143865 : (0 : ℤ) ≤ n := by positivity
    rw [hC.w556807 Ω F _ (by rw [w198911 hC w029106]; nlinarith), w198911 hC w029106]
  have w137697 : ∀ n : ℕ, n₀ ≤ n → ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.w931005, β.2.v494659 (n * min 0 (β.2.v121985 (V.red β.1 f))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, w236986 L (S.K i) : ℤ) = n * ∑ i, (v964276 L (V.red i f)).w438562 + S.n ∧
      finrank Ω (w169090 Ω (w757547 n f)) ≤ finrank L U ∧
      (finrank L U ≤ finrank Ω (w169090 Ω (w757547 n f)) → ∀ y ∈ U, ∃ a ∈ w169090 Ω (w757547 n f),
        ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i) := by
    intro n hn
    obtain ⟨U, hUf, w262958, w563258⟩ := hn₀ n hn
    have w428092 : ∀ a ∈ w169090 Ω (w757547 n f), (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U := by
      intro a ha hva
      obtain ⟨hA, w920755⟩ := w036682 n a ha hva
      exact (w262958 _).2 ⟨w920755, fun β hβ => (hB β hβ).1.2.2 a hA⟩
    exact ⟨U, hUf, w262958, w563258, w542852 L Ω F b S V hb hV _ U (w493687 n) hUf w428092⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, -, w563258, hle, -⟩ := w137697 (n₀ + 2 * w236986 Ω F) (Nat.le_add_right _ _)
    have h1 := hW (n₀ + 2 * w236986 Ω F) (Nat.le_add_left _ _)
    have h2 : (finrank Ω (w169090 Ω (w757547 (n₀ + 2 * w236986 Ω F) f)) : ℤ) ≤ finrank L U := by
      exact_mod_cast hle
    rw [hd] at h1
    have h3 : ((∑ i, w236986 L (S.K i) + B.card + 1 : ℕ) : ℤ) ≤ ((w236986 Ω F + S.n : ℕ) : ℤ) := by
      push_cast at w563258 h1 ⊢
      linarith
    exact_mod_cast h3
  · intro w112245 q w094685 w423175
    have w512847 : ∀ i, {P : w877358 L (S.K i) | P.v121985 (V.red i f) ≠ 0}.Finite := fun i =>
      hC.w907986 L (S.K i) _ (fun h => hnc i 0 (by simp [h]))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, ∑ P ∈ (w512847 i).toFinset, (-(P.v121985 (q i))).toNat := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n₀ + 2 * w236986 Ω F + N := ⟨_, rfl⟩
    obtain ⟨U, -, w262958, w563258, -, w018716⟩ := w137697 n (by omega)
    have w908310 : q ∈ U := by
      refine (w262958 q).2 ⟨fun β => ?_, w423175⟩
      have w159613 : (n : ℤ) * min 0 (β.2.v121985 (V.red β.1 f)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
      by_cases hr : V.w799124 f β
      · exact β.2.w826404 w159613 (w094685 β hr)
      · have hr' := not_or.1 hr
        have hneg : β.2.v121985 (V.red β.1 f) < 0 := by
          have h := hr'.2
          omega
        rcases eq_or_ne (q β.1) 0 with h0 | h0
        · exact Or.inl h0
        · right
          have w144009 : β.2 ∈ (w512847 β.1).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ne_of_lt hneg
          have hle : (-(β.2.v121985 (q β.1))).toNat ≤ N := by
            rw [hN]
            exact le_trans (Finset.single_le_sum (f := fun P => (-(P.v121985 (q β.1))).toNat)
              (fun _ _ => Nat.zero_le _) w144009)
              (Finset.single_le_sum (f := fun i => ∑ P ∈ (w512847 i).toFinset, (-(P.v121985 (q i))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ β.1))
          have h1 : min 0 (β.2.v121985 (V.red β.1 f)) ≤ -1 := min_le_of_right_le (by omega)
          have h2 : (n : ℤ) * min 0 (β.2.v121985 (V.red β.1 f)) ≤ (n : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : N ≤ n := by omega
          omega
    have hle : finrank L U ≤ finrank Ω (w169090 Ω (w757547 n f)) := by
      have h1 := hW n (by omega)
      rw [hd] at h1
      have w718143 : ((w236986 Ω F + S.n : ℕ) : ℤ) ≤ ((∑ i, w236986 L (S.K i) + B.card + 1 : ℕ) : ℤ) := by
        exact_mod_cast w112245
      have h4 : (finrank L U : ℤ) ≤ finrank Ω (w169090 Ω (w757547 n f)) := by
        push_cast at w718143 w563258 h1
        linarith
      exact_mod_cast h4
    obtain ⟨a, ha, w418967⟩ := w018716 hle q w908310
    exact ⟨a, (w036682 n a ha fun i => (w418967 i).1).1, fun i => (w418967 i).2⟩

end w439130.w902588.w984841
