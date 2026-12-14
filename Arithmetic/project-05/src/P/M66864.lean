module
public import P.M42117
public import P.M03308
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w142503
open MvPolynomial NumberField Module

variable {k : Type} [Field k] {r : ℕ}

private theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w097830 {q : MvPolynomial (Fin (r + 1)) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (c N : ℕ) (b : Fin (r + 1)) (hc : 0 < c) (hN : c * q.totalDegree ≤ N) :
    (q ^ c * X b ^ (N - c * q.totalDegree)).IsHomogeneous N := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_pow hc.ne', zero_mul]
    exact isHomogeneous_zero _ _ _
  · have ht := hq.totalDegree h0
    have := (hq.pow c).mul (isHomogeneous_X_pow b (N - c * q.totalDegree))
    convert this using 1
    rw [ht] at hN ⊢
    rw [mul_comm n c]
    exact (Nat.add_sub_cancel' hN).symm

private theorem w433036 {ι₁ : Type} {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    (w451795 : ∀ j, ∃ n, (v930599 (law j o)).IsHomogeneous n) (w169822 : ∀ j, (v930599 (law j o)).totalDegree ≤ g)
    (hσ : v178736 σ) (w926862 : ∀ i, (σ i).totalDegree ≤ g) (κ) :
    (w530627 g o law σ κ).IsHomogeneous (2 * g) := by
  rcases κ with ⟨j, b⟩ | ⟨i, l⟩
  · obtain ⟨n, hn⟩ := w451795 j
    exact w097830 hn 2 (2 * g) b (by norm_num) (by have := w169822 j; omega)
  · obtain ⟨n, hn⟩ := hσ i
    have := w097830 hn 1 (2 * g) l one_pos (by have := w926862 i; omega)
    simpa [w530627] using this

private theorem w903812 (S : w192698) {m : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    {ι₁ : Type} {law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hσ : v178736 σ) (w512847 : w222415 S σ) (hL : w406794 S σ law) {e : Fin (S.r + 1) → S.E}
    {w737203 : Fin (S.r + 1)} (he : (0 : S.G.v294081 S.E).v753664 e) (he₀ : e w737203 = 1) (g : ℕ) {x : Fin (S.r + 1) → S.E}
    (hx : x ≠ 0) : ∃ κ, aeval x (w530627 g w737203 law σ κ) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  by_cases w507174 : ∀ i, aeval x (σ i) = 0
  · obtain ⟨P, hP⟩ := w512847 x hx w507174
    have w365465 : P.w662836 σ := (w473788.v294081.v753664.w660725 hσ hP).2 w507174
    obtain ⟨⟨j, l', hjl⟩, hs⟩ := hL P P x x w365465 w365465 hP hP
    have h0 := hs j l' hjl
    rw [sub_self] at h0
    obtain ⟨u, hu, w219420⟩ := w473788.v294081.v753664.w317189 he h0
    have hg : aeval x (v930599 (law j w737203)) = u := by
      rw [w451843]
      have := congrFun w219420 w737203
      simpa [he₀] using this
    refine ⟨.inl (j, l), ?_⟩
    simp [w530627, hg, hu, hl]
  · push Not at w507174
    obtain ⟨i, hi⟩ := w507174
    exact ⟨.inr (i, l), by simp [w530627, hi, hl]⟩

private theorem w513692 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o b : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k} {N : ℕ}
    (ha : ∑ κ, a κ * w530627 g o law σ κ = X b ^ N) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hxb : x b = 1) (hx : ∀ i, aeval x (σ i) = 0) :
    ∑ j, aeval x (v668546 g o law a j) * aeval x (v930599 (law j o)) ^ 2 = 1 := by
  have h := congrArg (aeval x) ha
  rw [map_pow, aeval_X, hxb, one_pow, map_sum, Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [w530627, map_mul, map_pow, aeval_X, hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    v668546, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring

private theorem w993980 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) :
    ∑ l, aeval x (w876970 g o law a i l) * D (x l) =
      ∑ j, aeval x (v668546 g o law a j) * w112743 (law j) o i x D := by
  simp only [w876970, w112743, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end w142503

open MvPolynomial NumberField Module w142503 in
theorem w383827 : w815147 := by
  intro G G' w513829 w316529 S g m n σ law hΛ hσ w512847 hL hg w926862 w169822
  classical
  let ι₁ := Fin n × Fin (g + 1) × Fin (g + 1)
  let eq := Fintype.equivFin ι₁
  let w997294 : Fin (Fintype.card ι₁) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    fun J l => w357250 (eq.symm J).2.1 (eq.symm J).2.2 (law (eq.symm J).1 l)
  have hL' : w406794 S σ w997294 := by
    have h := w946216 S hσ hL w169822
    intro P Q x y hP hQ hx hy
    obtain ⟨⟨J, l, w513829⟩, hs⟩ := h P Q x y hP hQ hx hy
    refine ⟨⟨eq J, l, by simpa [w997294] using w513829⟩, fun J l w513829 => ?_⟩
    exact hs (eq.symm J) l w513829
  have w521748 : ∀ J l, w002600 (w997294 J l) (eq.symm J).2.1 (eq.symm J).2.2 :=
    fun J l => w597419 _ _ _
  obtain ⟨w737203, e, heC, he⟩ := w473788.v294081.w940428 S.homogeneous (0 : S.G.v294081 S.E)
  have he₀ : e w737203 = 1 := heC.2.1
  have w237745 : ∀ J l, (w997294 J l).totalDegree ≤ g := fun J l => by
    refine le_trans ?_ (w169822 (eq.symm J).1 l)
    unfold totalDegree
    exact Finset.sup_mono (w241537 _ _ _)
  have w646292 : ∀ J, (v930599 (w997294 J w737203)).totalDegree ≤ g := fun J => (w487050 _).trans (w237745 J w737203)
  let f := w530627 g w737203 w997294 σ
  have hhom : ∀ κ, (f κ).IsHomogeneous (2 * g) :=
    w433036 (fun J => ⟨_, (w521748 J w737203).w598036⟩) w646292 hσ w926862
  have w579418 : ∀ y : Fin (S.r + 1) → AlgebraicClosure S.k, (∀ κ, aeval y (f κ) = 0) → y = 0 := by
    intro y hy
    let φ : AlgebraicClosure S.k →ₐ[S.k] S.E := (IsAlgClosure.equiv S.k (AlgebraicClosure S.k) S.E).toAlgHom
    by_contra hy0
    have hx : (fun l => φ (y l)) ≠ 0 := fun h =>
      hy0 (funext fun l => φ.injective (by simpa using congrFun h l))
    obtain ⟨κ, hκ⟩ := w903812 S hσ w512847 hL' he he₀ g hx
    apply hκ
    have h := congrArg φ (hy κ)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
    exact h
  have hcard : Fintype.card (Fin (S.r + 1)) +
      Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) + 2 * g ≤ (g + 2) ^ 4 := by
    simp only [ι₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * (g + 1) * (g + 1) * (S.r + 1) ≤ (g + 1) * (g + 1) * (g + 1) * (g + 1) := by
      gcongr <;> omega
    have h2 : m * (S.r + 1) ≤ (g + 1) * (g + 1) := by gcongr <;> omega
    nlinarith [h1, h2]
  have hC := fun b => w316529 ((g + 2) ^ 4) (2 * g) S.k (Fin (S.r + 1)) _ f hcard hhom w579418 b
  choose N a ha using hC
  refine ⟨fun i b l => w876970 g w737203 w997294 (a b) i l, ⟨fun a' i => aeval e (S.ω.c a' w737203 i), ?_⟩, ?_⟩
  · intro L _ _ _ _ o x w122053 hxo w507174
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
    have hW : ∀ b (y : Fin (S.r + 1) → L), y b = 1 → (∀ i, aeval y (σ i) = 0) →
        ∑ J, aeval y (v668546 g w737203 w997294 (a b) J) * aeval y (v930599 (w997294 J w737203)) ^ 2 = 1 :=
      fun b y hyb w029413 => w513692 (ha b).1 hyb w029413
    refine ⟨⟨w122053, hxo, w438530 S hσ w512847 hx0 w507174⟩, fun D => ⟨fun a' => ?_, fun i b hxb => ?_⟩⟩
    · rw [← mul_one (S.ω.v080867 a' o x D), ← hW o x hxo w507174, Finset.mul_sum]
      simp only [Algebra.smul_def, w993980]
      calc ∑ J, S.ω.v080867 a' o x D * (aeval x (v668546 g w737203 w997294 (a o) J) * aeval x (v930599 (w997294 J w737203)) ^ 2)
          = ∑ J, aeval x (v668546 g w737203 w997294 (a o) J) * (aeval x (v930599 (w997294 J w737203)) ^ 2 * S.ω.v080867 a' o x D) :=
            Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ J, aeval x (v668546 g w737203 w997294 (a o) J) *
              ∑ i, algebraMap S.E L (aeval e (S.ω.c a' w737203 i)) * w112743 (w997294 J) w737203 i x D := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [w922179 S hΛ hσ w512847 hL' he he₀ hxo w507174 D J a']
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    · set y : Fin (S.r + 1) → L := fun j => x j / x b with hy
      have hyb : y b = 1 := div_self hxb
      have w500833 : y = (x b)⁻¹ • x := funext fun j => by
        show x j / x b = (x b)⁻¹ * x j
        rw [div_eq_inv_mul]
      have w029413 : ∀ i, aeval y (σ i) = 0 := fun i => by
        obtain ⟨d, hd⟩ := hσ i
        rw [w500833, w142503.w465852 hd, w507174 i, mul_zero]
      rw [hΛ b]
      simp only [w252018, Finset.notMem_empty, if_false]
      change _ = ∑ l, aeval y (w876970 g w737203 w997294 (a b) i l) * D (y l)
      rw [w993980, w993980]
      set t := (x b)⁻¹
      let w903079 : Fin (Fintype.card ι₁) → ℕ := fun J => ((eq.symm J).2.1 : ℕ) + (eq.symm J).2.2
      have hgy : ∀ J, aeval y (v930599 (w997294 J w737203)) = t ^ w903079 J * aeval x (v930599 (w997294 J w737203)) := fun J => by
        rw [w500833]
        exact w928323 (w521748 J w737203) t x
      have w566506 : ∀ J, w112743 (w997294 J) w737203 i y D = t ^ (2 * w903079 J) * w112743 (w997294 J) w737203 i x D := fun J => by
        rw [w500833]
        exact w849543 (w521748 J) D w737203 i t x
      have hK := fun J J' => w155670 S hσ w512847 hL' he he₀ hx0 w507174 D J J' i
      have hWx := hW o x hxo w507174
      have w395006 := hW b y hyb w029413
      calc ∑ J, aeval x (v668546 g w737203 w997294 (a o) J) * w112743 (w997294 J) w737203 i x D
          = (∑ J, aeval x (v668546 g w737203 w997294 (a o) J) * w112743 (w997294 J) w737203 i x D) *
              ∑ J', aeval y (v668546 g w737203 w997294 (a b) J') * aeval y (v930599 (w997294 J' w737203)) ^ 2 := by
            rw [w395006, mul_one]
        _ = (∑ J, aeval x (v668546 g w737203 w997294 (a o) J) * aeval x (v930599 (w997294 J w737203)) ^ 2) *
              ∑ J', aeval y (v668546 g w737203 w997294 (a b) J') * w112743 (w997294 J') w737203 i y D := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
            rw [hgy J', w566506 J']
            linear_combination (aeval x (v668546 g w737203 w997294 (a o) J) * aeval y (v668546 g w737203 w997294 (a b) J') *
              t ^ (2 * w903079 J')) * hK J J'
        _ = _ := by rw [hWx, one_mul]
  · intro i b l
    have w732630 : 0 ≤ ∑ i, w913095 (σ i) := Finset.sum_nonneg fun i _ => w170640 _
    have w308160 : 0 ≤ ∑ j, ∑ l, w913095 (law j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => w170640 _
    have hw0 : (0 : ℝ) ≤ finrank ℚ S.k := Nat.cast_nonneg _
    obtain ⟨s, w333378⟩ : ∃ s : ℝ, s = ∑ i, w913095 (σ i) + ∑ j, ∑ l, w913095 (law j l) + finrank ℚ S.k :=
      ⟨_, rfl⟩
    rw [← w333378]
    have hs : (finrank ℚ S.k : ℝ) ≤ s := by linarith
    have hs0 : 0 ≤ s := hw0.trans hs
    have w970281 : ∀ j l, w913095 (law j l) ≤ (1 : ℕ) * s := fun j l => by
      have h1 : w913095 (law j l) ≤ ∑ l, w913095 (law j l) :=
        Finset.single_le_sum (fun l _ => w170640 _) (Finset.mem_univ l)
      have h2 : ∑ l, w913095 (law j l) ≤ ∑ j, ∑ l, w913095 (law j l) :=
        Finset.single_le_sum (f := fun j => ∑ l, w913095 (law j l))
          (fun j _ => Finset.sum_nonneg fun l _ => w170640 _) (Finset.mem_univ j)
      push_cast
      linarith
    have w845741 : ∀ i, w913095 (σ i) ≤ (1 : ℕ) * s := fun i => by
      have h1 : w913095 (σ i) ≤ ∑ i, w913095 (σ i) :=
        Finset.single_le_sum (fun i _ => w170640 _) (Finset.mem_univ i)
      push_cast
      linarith
    obtain ⟨C0, w819175⟩ : ∃ C0, C0 = g + 1 + (g + 1) ^ (S.r + 1 + (S.r + 1)) := ⟨_, rfl⟩
    have w383105 : ∀ j l, w336496 C0 s (law j l) := fun j l => by
      have := w813066 (w169822 j l) (w970281 j l) hs0
      simpa [w819175, Fintype.card_sum, Fintype.card_fin] using this
    have w413779 : ∀ i, w336496 C0 s (σ i) := fun i => by
      refine (w813066 (w926862 i) (w845741 i) hs0).mono ?_ hs0
      simp only [w819175, Fintype.card_fin]
      have : (g + 1) ^ (S.r + 1) ≤ (g + 1) ^ (S.r + 1 + (S.r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have w863462 : ∀ J l, w336496 C0 s (w997294 J l) := fun J l => (w383105 _ _).w357250 _ _
    obtain ⟨C1, w821773⟩ : ∃ C1, C1 = ((C0 + 1) ^ 2 + 1) ^ 2 := ⟨_, rfl⟩
    have w542554 : (C0 + 1) ^ 2 ≤ C1 := by rw [w821773]; nlinarith
    have w578198 : C0 ≤ C1 := le_trans (by nlinarith) w542554
    have w317364 : ∀ J, w336496 C1 s (v930599 (w997294 J w737203)) := fun J => ((w863462 J w737203).v930599 hs).mono w542554 hs0
    have hpS : ∀ J i l, w336496 C1 s (v930599 (pderiv (Sum.inl l) (w997294 J i))) := fun J i l => by
      have := (((w863462 J i).v282541 hs (Sum.inl l)).v930599 hs)
      rw [w821773]
      exact this.mono (by nlinarith) hs0
    have w966006 : ∀ J i, w336496 C1 s (v930599 (w997294 J i)) := fun J i => ((w863462 J i).v930599 hs).mono w542554 hs0
    obtain ⟨w171972, w221389⟩ : ∃ w171972, w171972 = (C1 + C1 + 1) ^ 4 := ⟨_, rfl⟩
    have w012405 : C1 ≤ w171972 := by
      rw [w221389]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨w534748, w234689⟩ : ∃ w534748, w534748 = 2 * (w171972 + w171972) := ⟨_, rfl⟩
    have w569101 : ∀ J i l, w336496 w534748 s (w279235 (w997294 J) w737203 i l) := fun J i l => by
      have := ((hpS J i l).mul hs (w317364 J)).v121055 hs ((w966006 J i).mul hs (hpS J w737203 l))
      rw [w234689, w221389]
      exact this
    obtain ⟨w790561, w726338⟩ : ∃ w790561, w790561 = w171972 + 2 * g := ⟨_, rfl⟩
    have w296595 : ∀ κ, w336496 w790561 s (f κ) := by
      rintro (⟨J, b'⟩ | ⟨i', l'⟩)
      · have h := ((w317364 J).mul hs (w317364 J)).v957142 b' (2 * g - 2 * (v930599 (w997294 J w737203)).totalDegree) hs0
        rw [← pow_two, mul_comm (X b' ^ _) _, ← w221389] at h
        exact h.mono (C' := w790561) (by rw [w726338]; omega) hs0
      · have h := (w413779 i').v957142 l' (2 * g - (σ i').totalDegree) hs0
        rw [mul_comm (X l' ^ _) _] at h
        exact h.mono (C' := w790561) (by rw [w726338]; have := w578198.trans w012405; omega) hs0
    obtain ⟨K, hK⟩ : ∃ K,
        K = Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) := ⟨_, rfl⟩
    have w021073 : ∑ κ, w913095 (f κ) + finrank ℚ S.k ≤ ((K * w790561 + 1 : ℕ) : ℝ) * s := by
      have h1 : ∑ κ, w913095 (f κ) ≤
          ∑ _κ : (Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1)), (w790561 : ℝ) * s :=
        Finset.sum_le_sum fun κ _ => (w296595 κ).2.2
      rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul] at h1
      have h2 : ((K * w790561 + 1 : ℕ) : ℝ) * s = (K : ℝ) * ((w790561 : ℝ) * s) + s := by push_cast; ring
      rw [h2]
      linarith
    obtain ⟨w109557, hD0⟩ : ∃ w109557, w109557 = G ((g + 2) ^ 4) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = w109557 * (K * w790561 + 1) := ⟨_, rfl⟩
    obtain ⟨w998768, w522864⟩ : ∃ w998768, w998768 = w109557 + H + (w109557 + 1) ^ (S.r + 1) := ⟨_, rfl⟩
    have haS : ∀ b κ, w336496 w998768 s (a b κ) := fun b κ => by
      obtain ⟨hd, hh⟩ := (ha b).2 κ
      have hh' : w913095 (a b κ) ≤ (H : ℝ) * s := by
        calc w913095 (a b κ) ≤ G ((g + 2) ^ 4) * (∑ κ, w913095 (f κ) + finrank ℚ S.k) := hh
          _ ≤ G ((g + 2) ^ 4) * (((K * w790561 + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left w021073 (Nat.cast_nonneg _)
          _ = (H : ℝ) * s := by rw [hH, hD0]; push_cast; ring
      have := w813066 (hd.trans hD0.symm.le) hh' hs0
      rw [w522864]
      simpa [Fintype.card_fin] using this
    obtain ⟨w930921, w312752⟩ : ∃ w930921, w930921 = 2 * (S.r + 1 + 1) ^ 2 * (w998768 + 2 * g) := ⟨_, rfl⟩
    have w945463 : ∀ b J, w336496 w930921 s (v668546 g w737203 w997294 (a b) J) := fun b J => by
      have := w336496.v078602 hs Finset.univ
        (f := fun b' => a b (.inl (J, b')) * X b' ^ (2 * g - 2 * (v930599 (w997294 J w737203)).totalDegree)) (C := w998768 + 2 * g)
        fun b' _ => by
          have h := (haS b (.inl (J, b'))).v957142 b' (2 * g - 2 * (v930599 (w997294 J w737203)).totalDegree) hs0
          rw [mul_comm (X b' ^ _) _] at h
          exact h.mono (C' := w998768 + 2 * g) (by omega) hs0
      rw [Finset.card_univ, Fintype.card_fin, ← w312752] at this
      exact this
    obtain ⟨w570065, w858042⟩ : ∃ w570065, w570065 = (w930921 + w534748 + 1) ^ 4 := ⟨_, rfl⟩
    obtain ⟨w182288, w067852⟩ : ∃ w182288, w182288 = 2 * (Fintype.card ι₁ + 1) ^ 2 * w570065 := ⟨_, rfl⟩
    have w944894 : w336496 w182288 s (w876970 g w737203 w997294 (a b) i l) := by
      have := w336496.v078602 hs Finset.univ
        (f := fun J => v668546 g w737203 w997294 (a b) J * w279235 (w997294 J) w737203 i l) (C := w570065) fun J _ => by
          rw [w858042]
          exact (w945463 b J).mul hs (w569101 J i l)
      rw [Finset.card_univ, Fintype.card_fin, ← w067852] at this
      exact this
    have hbound : w182288 ≤ G' g := by
      have hG := w513829.1
      have w079641 : ∀ {x}, x ≤ g → x ≤ G^[2] g := fun hx => hx.trans (hG.w016201 2 g)
      have c2 : ∀ {x}, x ≤ 1000 → x ≤ G^[2] g := fun hx => hx.trans (hG.w397981 g)
      have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
      have c : ∀ {x} j, x ≤ 1000 → 2 ≤ j → x ≤ G^[j] g := fun j hx hj => up (c2 hx) hj
      have e1 : g + 1 ≤ G^[3] g := hG.v707039 (w079641 le_rfl) (c2 (by norm_num))
      have w485201 : S.r + 1 ≤ G^[3] g := hG.v707039 (w079641 (by omega)) (c2 (by norm_num))
      have e2 : S.r + 1 + (S.r + 1) ≤ G^[4] g := hG.v707039 w485201 w485201
      have w694113 : (g + 1) ^ (S.r + 1 + (S.r + 1)) ≤ G^[5] g := hG.v049081 (up e1 (by norm_num)) e2
      have w033666 : C0 ≤ G^[6] g := by
        rw [w819175]
        exact hG.v707039 (up e1 (by norm_num)) w694113
      have w574061 : C1 ≤ G^[10] g := by
        rw [w821773]
        have a1 : C0 + 1 ≤ G^[7] g := hG.v707039 w033666 (c 6 (by norm_num) (by norm_num))
        have a2 : (C0 + 1) ^ 2 ≤ G^[8] g := hG.v049081 a1 (c 7 (by norm_num) (by norm_num))
        have a3 : (C0 + 1) ^ 2 + 1 ≤ G^[9] g := hG.v707039 a2 (c 8 (by norm_num) (by norm_num))
        exact hG.v049081 a3 (c 9 (by norm_num) (by norm_num))
      have w727708 : w171972 ≤ G^[13] g := by
        rw [w221389]
        have a1 : C1 + C1 ≤ G^[11] g := hG.v707039 w574061 w574061
        have a2 : C1 + C1 + 1 ≤ G^[12] g := hG.v707039 a1 (c 11 (by norm_num) (by norm_num))
        exact hG.v049081 a2 (c 12 (by norm_num) (by norm_num))
      have w586233 : w534748 ≤ G^[15] g := by
        rw [w234689]
        exact hG.v904578 (c 14 (by norm_num) (by norm_num)) (hG.v707039 w727708 w727708)
      have eg : 2 * g ≤ G^[3] g := hG.v904578 (c2 (by norm_num)) (w079641 le_rfl)
      have w734877 : w790561 ≤ G^[14] g := by
        rw [w726338]
        exact hG.v707039 w727708 (up eg (by norm_num))
      have w188036 : (g + 2) ^ 4 ≤ G^[4] g :=
        hG.v049081 (hG.v707039 (w079641 le_rfl) (c2 (by norm_num))) (c 3 (by norm_num) (by norm_num))
      have hKP : K ≤ (g + 2) ^ 4 := by
        have h := hcard
        rw [← hK] at h
        exact le_trans (Nat.le_add_left K _) (le_trans (Nat.le_add_right _ (2 * g)) h)
      have w089285 : K ≤ G^[4] g := hKP.trans w188036
      have w931234 : w109557 ≤ G^[5] g := by
        rw [hD0]
        exact hG.v073861 w188036
      have w341140 : H ≤ G^[17] g := by
        rw [hH]
        have a1 : K * w790561 ≤ G^[15] g := hG.v904578 (up w089285 (by norm_num)) w734877
        have a2 : K * w790561 + 1 ≤ G^[16] g := hG.v707039 a1 (c 15 (by norm_num) (by norm_num))
        exact hG.v904578 (up w931234 (by norm_num)) a2
      have w824796 : w998768 ≤ G^[19] g := by
        rw [w522864]
        have a1 : w109557 + H ≤ G^[18] g := hG.v707039 (up w931234 (by norm_num)) w341140
        have a2 : w109557 + 1 ≤ G^[6] g := hG.v707039 w931234 (c 5 (by norm_num) (by norm_num))
        have a3 : (w109557 + 1) ^ (S.r + 1) ≤ G^[7] g := hG.v049081 a2 (up w485201 (by norm_num))
        exact hG.v707039 a1 (up a3 (by norm_num))
      have w499652 : w930921 ≤ G^[21] g := by
        rw [w312752]
        have a1 : w998768 + 2 * g ≤ G^[20] g := hG.v707039 w824796 (up eg (by norm_num))
        have a2 : S.r + 1 + 1 ≤ G^[4] g := hG.v707039 w485201 (c 3 (by norm_num) (by norm_num))
        have a3 : (S.r + 1 + 1) ^ 2 ≤ G^[5] g := hG.v049081 a2 (c 4 (by norm_num) (by norm_num))
        have w560602 : 2 * (S.r + 1 + 1) ^ 2 ≤ G^[6] g := hG.v904578 (c 5 (by norm_num) (by norm_num)) a3
        exact hG.v904578 (up w560602 (by norm_num)) a1
      have w155865 : w570065 ≤ G^[24] g := by
        rw [w858042]
        have a1 : w930921 + w534748 ≤ G^[22] g := hG.v707039 w499652 (up w586233 (by norm_num))
        have a2 : w930921 + w534748 + 1 ≤ G^[23] g := hG.v707039 a1 (c 22 (by norm_num) (by norm_num))
        exact hG.v049081 a2 (c 23 (by norm_num) (by norm_num))
      have w076243 : Fintype.card ι₁ ≤ K := by
        rw [hK]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
      have w117542 : w182288 ≤ G^[25] g := by
        rw [w067852]
        have a1 : Fintype.card ι₁ + 1 ≤ G^[5] g := hG.v707039 (w076243.trans w089285) (c 4 (by norm_num) (by norm_num))
        have a2 : (Fintype.card ι₁ + 1) ^ 2 ≤ G^[6] g := hG.v049081 a1 (c 5 (by norm_num) (by norm_num))
        have a3 : 2 * (Fintype.card ι₁ + 1) ^ 2 ≤ G^[7] g := hG.v904578 (c 6 (by norm_num) (by norm_num)) a2
        exact hG.v904578 (up a3 (by norm_num)) w155865
      exact w513829.lift.le w117542 (by norm_num)
    exact ⟨w944894.1.trans hbound, w944894.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) hs0)⟩

end w387988.w430892
