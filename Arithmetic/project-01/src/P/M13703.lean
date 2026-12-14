module
public import P.M00268

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module w121505 w950109

private def w526962 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

private lemma w548464 (F : ℕ → ℕ) (M : ℕ) : M ≤ w526962 F M := le_max_left _ _

private lemma w292394 (F : ℕ → ℕ) (M : ℕ) : F M ≤ w526962 F M := le_max_right _ _

private def w363489 (w620216 F₁ F₂ F₃ c₀ F₄ w161309 w145493 : ℕ → ℕ) (w850765 w959162 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := w526962 F₁ (w526962 w620216 N)
  let M₃ := w526962 F₃ (w526962 F₂ M₁)
  let M₄ := w526962 F₄ M₃
  let M₅ := max M₄ (w850765 M₄ (c₀ M₃))
  2 * F₂ M₁ + w850765 M₄ (c₀ M₃) + w161309 M₅ + (2 * w145493 M₅ * (a + a' + 1) + 1) +
    w959162 M₅ (c₀ M₃) * (a + a' + 1)

private lemma w926963 {w620216 F₁ F₂ F₃ c₀ F₄ w161309 w145493 : ℕ → ℕ}
    {w850765 w959162 : ℕ → ℕ → ℕ} (w400273 : Computable w620216) (w364681 : Computable F₁) (w761486 : Computable F₂)
    (w602889 : Computable F₃) (w315330 : Computable c₀) (w206933 : Computable F₄) (w497335 : Computable w161309)
    (w864062 : Computable w145493) (w186345 : Computable₂ w850765) (w483572 : Computable₂ w959162) :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
      w363489 w620216 F₁ F₂ F₃ c₀ F₄ w161309 w145493 w850765 w959162 x.1 x.2.2.1 x.2.2.2) := by
  have w947723 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x + h x := fun hf hh => Primrec.nat_add.to_comp.comp hf hh
  have w040872 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x * h x := fun hf hh => Primrec.nat_mul.to_comp.comp hf hh
  have w262642 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => max (f x) (h x) := fun hf hh => Primrec.nat_max.to_comp.comp hf hh
  have cS : ∀ {F : ℕ → ℕ} {f : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable F → Computable f →
      Computable fun x => w526962 F (f x) := fun hF hf => w262642 hf (hF.comp hf)
  have w004186 : ∀ k : ℕ, Computable fun _ : ℕ × ℕ × ℕ × ℕ => k := fun k => Computable.const k
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hA : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 + x.2.2.2 + 1 :=
    w947723 (w947723 (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (w004186 1)
  have hM₁ := cS w364681 (cS w400273 hN)
  have w188905 := cS w602889 (cS w761486 hM₁)
  have hc := w315330.comp w188905
  have w117832 := cS w206933 w188905
  have h₅ := w186345.comp w117832 hc
  have w762459 := w262642 w117832 h₅
  exact w947723 (w947723 (w947723 (w947723 (w040872 (w004186 2) (w761486.comp hM₁)) h₅) (w497335.comp w762459))
    (w947723 (w040872 (w040872 (w004186 2) (w864062.comp w762459)) hA) (w004186 1))) (w040872 (w483572.comp w762459 hc) hA)

private lemma w888144 {𝒞 : Cone} {N M : ℕ} (h : 𝒞.w016848 N) (hNM : N ≤ M) :
    𝒞.w016848 M := by
  obtain ⟨w083519, q, w477261, hcard, hG, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, heq⟩ := h
  have w512847 : (N : ℤ) ≤ M := by exact_mod_cast hNM
  refine ⟨w083519, q, w477261, hcard.trans hNM,
    fun G hG' => ⟨(hG G hG').1.trans hNM, fun a => ((hG G hG').2 a).trans w512847⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hNM,
      fun k => ⟨((hq y).2.2.2 k).1.trans hNM, fun a => (((hq y).2.2.2 k).2 a).trans w512847⟩⟩,
    hθ.trans hNM, hη.trans hNM, hΦ.trans hNM, hA.trans hNM, fun y => (hwt y).trans hNM,
    hk.trans hNM, fun f => ⟨(hW f).1.trans hNM, fun a => ((hW f).2 a).trans w512847⟩,
    fun α => ⟨(hΔ α).1.trans hNM, fun a => ((hΔ α).2 a).trans w512847⟩,
    fun α i => ⟨(heq α i).1.trans hNM, fun a => ((heq α i).2 a).trans w512847⟩⟩

private lemma w127684 {𝒞 : Cone} {N : ℕ} (h : 𝒞.w016848 N) : 𝒞.k₁ ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h
  exact hk

private lemma w175166 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : w950109 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.w439252 C t y) :
    D.w439252 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, w758661, b₆, w993495⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (w993495 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, w264725⟩ := w758661 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (w264725 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, w264725⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (w264725 f).trans h₁⟩

private lemma w565615 {x j : ℝ} {c c' : ℕ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj)

private lemma w233950 {n : ℤ} (hn : 0 < n) : w439130.v023688 n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold w439130.v023688
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma w569752 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hx : |(x : ℝ)| ≤ n * Real.exp c) : w439130.v023688 x ≤ Real.log n + c := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : 1 ≤ Real.exp c := Real.one_le_exp hc
  unfold w439130.v023688
  rw [← Real.log_exp c, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx

private lemma w157142 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < w642414 S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma w606375 {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : w121505 𝒞 d₀ d' → ℤ} (h : w209210 d₀ d' X S ζ) : ζ (v485645 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def w169093 {𝒞 : Cone} {d₀ d' : ℕ} (w821149 w724875 w891929 : w121505 𝒞 d₀ d' → ℤ)
    (w890194 : Fin 6 → ℤ) : w121505 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => w821149 (Sum.inl (true, l))
  | Sum.inl (false, l) => w724875 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => w891929 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => w890194 i

theorem w836010 : w420790 := by
  rintro ⟨w620216, w400273, w095606⟩ ⟨F₁, w364681, w792862⟩ ⟨F₂, w761486, w074880⟩ ⟨F₃, w602889, w572634⟩ ⟨w608322, F₄, w315330, w206933, w194334⟩
    ⟨w850765, w186345, w790002⟩ ⟨w161309, w497335, w364377⟩ w609883 ⟨w145493, w864062, w988592⟩ ⟨w959162, w483572, w094850⟩ w538368
  refine ⟨fun n => 2 * (n + 1), fun N _ a a' => w363489 w620216 F₁ F₂ F₃ w608322 F₄ w161309 w145493 w850765 w959162
    N a a', (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ)).to_comp,
    w926963 w400273 w364681 w761486 w602889 w315330 w206933 w497335 w864062 w186345 w483572, ?_⟩
  intro 𝒞 N g e d n h𝒞 hg w469849 heN w490760 a ha d₀ d' a' a₀ α L L' _ _ _ _ _ hL hL' hd t y hadj hrel
    hΔ ht w677666
  subst hL hL'
  obtain ⟨M₀, w140021⟩ : ∃ M, M = w526962 w620216 N := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = w526962 F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = w526962 F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨M₃, w188905⟩ : ∃ M, M = w526962 F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = w608322 M₃ := ⟨_, rfl⟩
  obtain ⟨M₄, w117832⟩ : ∃ M, M = w526962 F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨M₅, w762459⟩ : ∃ M, M = max M₄ (w850765 M₄ c₀) := ⟨_, rfl⟩
  have w517777 : w363489 w620216 F₁ F₂ F₃ w608322 F₄ w161309 w145493 w850765 w959162 N a a' =
      2 * F₂ M₁ + w850765 M₄ c₀ + w161309 M₅ + (2 * w145493 M₅ * (a + a' + 1) + 1) +
        w959162 M₅ c₀ * (a + a' + 1) := by
    subst w140021 hM₁ hM₂ w188905 hc₀ w117832 w762459; rfl
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨C₃, w512983⟩ : ∃ C, C = F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨C₄, w538917⟩ : ∃ C, C = F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨C₅, w400955⟩ : ∃ C, C = w850765 M₄ c₀ := ⟨_, rfl⟩
  obtain ⟨C₆, w664067⟩ : ∃ C, C = w161309 M₅ := ⟨_, rfl⟩
  obtain ⟨C₇, w887118⟩ : ∃ C, C = w145493 M₅ := ⟨_, rfl⟩
  obtain ⟨C₈, w157252⟩ : ∃ C, C = w959162 M₅ c₀ := ⟨_, rfl⟩
  have n₀ : N ≤ M₀ := w140021 ▸ w548464 _ _
  have h₀ : w620216 N ≤ M₀ := w140021 ▸ w292394 _ _
  have n₁ : M₀ ≤ M₁ := hM₁ ▸ w548464 _ _
  have k₁ : C₁ ≤ M₁ := hC₁ ▸ hM₁ ▸ w292394 _ _
  have n₂ : M₁ ≤ M₂ := hM₂ ▸ w548464 _ _
  have k₂ : C₂ ≤ M₂ := hC₂ ▸ hM₂ ▸ w292394 _ _
  have n₃ : M₂ ≤ M₃ := w188905 ▸ w548464 _ _
  have k₃ : C₃ ≤ M₃ := w512983 ▸ w188905 ▸ w292394 _ _
  have n₄ : M₃ ≤ M₄ := w117832 ▸ w548464 _ _
  have k₄ : C₄ ≤ M₄ := w538917 ▸ w117832 ▸ w292394 _ _
  have w337845 : M₄ ≤ M₅ := w762459 ▸ le_max_left _ _
  have w405401 : C₅ ≤ M₅ := w400955 ▸ w762459 ▸ le_max_right _ _
  set K : ℕ := max 𝒞.k₁ (w620216 N) with hK
  have w571724 : K ≤ M₀ := max_le ((w127684 h𝒞).trans n₀) h₀
  have hN : w256841 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at w677666
  set ε : ℝ := 1 / ((n : ℝ) + 1) with w262948
  have hε : 0 < ε := by positivity
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ w256841 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hC₀ : (0 : ℝ) ≤ (w363489 w620216 F₁ F₂ F₃ w608322 F₄ w161309 w145493 w850765 w959162 N a a' : ℕ) :=
    Nat.cast_nonneg _
  have w771924 : 0 ≤ ((e : ℝ) + ε) * w256841 t := mul_nonneg (by positivity) w513829
  have w162930 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.w071940 t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at w677666
    linarith
  have w790760 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ (K : ℝ) * (w256841 t + 1) := by
    have w703229 := w095606 𝒞 N h𝒞 L L' t y hrel
    rw [mul_div_assoc, ← hN] at w703229
    have h₁ := mul_le_mul_of_nonneg_left w703229 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * w256841 t + w620216 N) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
    have hch : (w620216 N : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hk w513829]
  have w926297 : 𝒞.w846342 d (K : ℝ) a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, w790760⟩
  have s₀ := w888144 h𝒞 n₀
  have s₁ := w888144 h𝒞 (n₀.trans n₁)
  have s₂ := w888144 h𝒞 (n₀.trans (n₁.trans n₂))
  have s₃ := w888144 h𝒞 (n₀.trans (n₁.trans (n₂.trans n₃)))
  have s₄ := w888144 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans n₄))))
  have s₅ := w888144 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans (n₄.trans w337845)))))
  obtain ⟨D, w675665, w826361, w731726, w027689, w049386, w214590, w101860⟩ :=
    w792862 𝒞 M₀ g d K a₀ α s₀ (by omega) (by omega) w571724 L L' t y w926297
  rw [← hC₁] at w826361 w731726 w027689 w049386 w214590 w101860
  obtain ⟨w821149, w518035, w628236, w055842⟩ := w074880 𝒞 M₁ g d K C₁ a₀ α s₁ (by omega) (by omega) (by omega) k₁
    L L' t y D w926297 w675665 w826361 w731726 w027689 w049386 w214590 w101860
  rw [← hC₂] at w628236 w055842
  have hn : 0 < w821149 (den true) := w518035.1
  have b₁₂ : (C₁ : ℝ) ≤ M₂ := by exact_mod_cast k₁.trans n₂
  obtain ⟨S, hSp, w935674, w961691⟩ := w572634 𝒞 M₂ g d K M₂ a₀ α s₂ (by omega) (by omega) (by omega) le_rfl
    L L' t y D (w821149 (den true)) w926297 w675665 (w175166 b₁₂ w826361)
    (w565615 hJ₁ (k₁.trans n₂) w731726) (w565615 hJ₁ (k₁.trans n₂) w027689)
    (fun v => w565615 hJ₁ (k₁.trans n₂) (w049386 v)) (w565615 hJ₁ (k₁.trans n₂) w214590)
    hn (w565615 hJ₁ k₂ w628236)
  rw [← w512983] at w961691
  have b₁₃ : (C₁ : ℝ) ≤ M₃ := by exact_mod_cast k₁.trans (n₂.trans n₃)
  obtain ⟨-, w979129⟩ := w194334 𝒞 M₃ g d K M₃ a₀ α s₃ (by omega) (by omega) (by omega) le_rfl
  obtain ⟨w557457, w970961, w379263, hS₁, hS₂, w716014, w501735, w439471, w713574⟩ := w979129 L L' t y D (w821149 (den true)) S
    w926297 w675665 (w175166 b₁₃ w826361)
    (fun v => w565615 hJ₁ (k₁.trans (n₂.trans n₃)) (w049386 v)) hSp w935674
    (w565615 hJ₁ k₃ w961691)
  rw [← hc₀] at w379263
  rw [← w538917] at hS₁ hS₂ w716014 w501735 w439471 w713574
  obtain ⟨w724875, w718756, w245289, w737034, w568478⟩ := w790002 𝒞 M₄ g d K M₄ c₀ a₀ α s₄ (by omega) (by omega)
    (by omega) le_rfl L L' t y w557457 S hSp w926297 w970961 w379263 (w565615 hJ₁ k₄ hS₁)
    (w565615 hJ₁ k₄ hS₂) (fun v => w565615 hJ₁ k₄ (w501735 v))
    (w565615 hJ₁ k₄ w439471) (fun f => w565615 hJ₁ k₄ (w713574 f))
  rw [← w400955] at w737034 w568478
  have hnS : 0 < w724875 (den false) := w718756.1
  have w591328 : C₁ ≤ M₅ := by omega
  have w571558 : C₂ ≤ M₅ := by omega
  have w634360 : C₄ ≤ M₅ := by omega
  obtain ⟨w891929, w141934, w057141⟩ := w364377 𝒞 M₅ g d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) le_rfl
    L L' t y D w557457 w926297 w675665 w970961 (w565615 hJ₁ w591328 w731726) (w565615 hJ₁ w634360 hS₁)
    (w565615 hJ₁ w591328 w027689) (w565615 hJ₁ w634360 w716014)
  rw [← w664067] at w057141
  obtain ⟨w640087, w393951⟩ := w988592 𝒞 M₅ g e d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) (by omega)
    le_rfl a a' L L' t y D w557457 (w821149 (den true)) (w724875 (den false)) w926297 w675665 w970961
    (w565615 hJ₁ w591328 w027689) (w565615 hJ₁ w634360 hS₂)
    (w565615 hJ₁ w591328 w214590) (w565615 hJ₁ w634360 w439471)
    (w565615 hJ₁ w634360 w716014) hn hnS (w565615 hJ₁ w571558 w628236)
    (w565615 hJ₁ w405401 w737034)
  rw [← w887118] at w393951
  obtain ⟨w890194, w637320⟩ := w609883 𝒞 (finrank ℚ L) (finrank ℚ L')
    (w467481 D w557457 (w821149 (den true)) (w724875 (den false)) g e a a') S w640087 hSp
  let ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := w169093 w821149 w724875 w891929 w890194
  obtain ⟨w883164, w634597⟩ := w637320 ζ fun _ => rfl
  have w742597 : D.w012522 _ _ true t y ζ := w518035
  have w489717 : w557457.w012522 _ _ false t y ζ := w718756
  have w597332 : w112390 _ _ D w557457 ζ := w141934
  have w557766 : w209210 _ _ (w467481 D w557457 (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    w883164
  obtain ⟨w317217, hunit⟩ := w538368 𝒞 g e d a a' K a₀ α L L' t y D w557457 S ζ w926297 w675665 w970961 w742597 w489717 w597332
    w557766
  have hu : ζ (v485645 2) = (w642414 S (w467481 D w557457 (w821149 (den true)) (w724875 (den false))
      g e a a').num : ℤ) := by
    rw [w883164.2.2.2.1, w606375 w883164]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have ha' : 2 * (n + 1) ≤ a := ha
    have h₂ : ((2 * (n + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast ha'
    push_cast at h₂
    rw [w262948, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have ha₀ : 0 < a := by
    have ha' : 2 * (n + 1) ≤ a := ha
    omega
  have w169087 := w094850 𝒞 M₅ g e d K M₅ c₀ a₀ α s₅ (by omega) (by omega) (by omega) (by omega) le_rfl
    a a' ha₀ L L' t y D w557457 (w821149 (den true)) (w724875 (den false)) S w926297 w675665
    (w175166 (by exact_mod_cast w591328) w826361) hSp w935674 hn w970961 w379263 hnS w245289
  rw [← w157252] at w169087
  have w080108 : w439130.v023688 (w821149 (den true)) = Real.log (w821149 (den true)) := w233950 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have w553929 : ((w363489 w620216 F₁ F₂ F₃ w608322 F₄ w161309 w145493 w850765 w959162 N a a' : ℕ) : ℝ) =
      2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) + C₈ * ((a : ℝ) + a' + 1) := by
    rw [w517777, ← hC₂, ← w400955, ← w664067, ← w887118, ← w157252]
    push_cast
    ring
  have c₂ : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have w319233 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have c₆ : (0 : ℝ) ≤ C₆ := Nat.cast_nonneg _
  have w114470 : (0 : ℝ) ≤ C₇ := Nat.cast_nonneg _
  have w509120 : (0 : ℝ) ≤ C₈ := Nat.cast_nonneg _
  have w781218 : (0 : ℝ) ≤ C₇ * ((a : ℝ) + a' + 1) := mul_nonneg w114470 hsum
  have w657319 : (0 : ℝ) ≤ C₈ * ((a : ℝ) + a' + 1) := mul_nonneg w509120 hsum
  refine ⟨ζ, w317217, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast w157142 hSp _
  · intro l
    change w439130.v023688 (ζ l) ≤ ((w363489 w620216 F₁ F₂ F₃ w608322 F₄ w161309 w145493 w850765 w959162 N a a' : ℕ) : ℝ) *
      (w256841 t + 1)
    rw [w553929]
    set s : ℝ := (a : ℝ) + a' + 1 with hs
    set T : ℝ := 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * s + 1) + C₈ * s with hT
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · have h₁ : w439130.v023688 (w724875 (Sum.inl (false, l))) ≤ C₅ * (w256841 t + 1) :=
          w568478 (Sum.inl (false, l)) rfl
        change w439130.v023688 (w724875 _) ≤ _
        exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
      · have h₁ := w569752 hn (Nat.cast_nonneg _) (w055842 (Sum.inl (true, l)) rfl)
        have h₂ : (C₂ : ℝ) ≤ C₂ * (w256841 t + 1) :=
          le_mul_of_one_le_right c₂ (by linarith)
        have h₃ : w439130.v023688 (w821149 (Sum.inl (true, l))) ≤ (2 * C₂) * (w256841 t + 1) := by
          linarith
        change w439130.v023688 (w821149 _) ≤ _
        exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := w057141 l
      change w439130.v023688 (w891929 _) ≤ _
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := w634597 i
      have h₂ : w439130.v023688 (w890194 i) ≤ (2 * C₇ * s + 1) * (w256841 t + 1) := by
        calc w439130.v023688 (w890194 i) ≤ 2 * (C₇ * s * (w256841 t + 1)) + 1 * (w256841 t + 1) := by
              linarith
          _ = (2 * C₇ * s + 1) * (w256841 t + 1) := by ring
      change w439130.v023688 (w890194 i) ≤ _
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
  · intro l hl
    change w439130.v023688 (ζ l) ≤ w439130.v023688 (ζ (den true)) +
      ((w363489 w620216 F₁ F₂ F₃ w608322 F₄ w161309 w145493 w850765 w959162 N a a' : ℕ) : ℝ)
    rw [w553929]
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [v232321])
      · have h₁ := w569752 hn (Nat.cast_nonneg _) (w055842 (Sum.inl (true, l)) rfl)
        change w439130.v023688 (w821149 _) ≤ w439130.v023688 (w821149 (den true)) + _
        rw [w080108]
        linarith
    · exact absurd hl (by simp [v232321])
  · change (a' : ℝ) * w439130.v023688 (w821149 (den true)) +
        a * (logHeight t / finrank ℚ L) / (2 * ((n : ℝ) + 1)) ≤
      Real.log ((ζ (v485645 2) : ℤ) : ℝ)
    rw [hu, w080108, ← hN, Int.cast_natCast]
    have w613749 : (a : ℝ) * w256841 t / (2 * ((n : ℝ) + 1)) = ε * a * w256841 t / 2 := by
      rw [w262948]
      field_simp
    rw [w613749]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L') -
      e * w256841 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * w256841 t + ((w363489 w620216 F₁ F₂ F₃ w608322 F₄ w161309 w145493 w850765 w959162 N a a' : ℕ) :
        ℝ) < Q := by rw [hQ]; linarith
    rw [w553929] at hQ₁
    have w437290 : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ w513829
    have w177481 : (0 : ℝ) ≤ 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) +
        C₈ * ((a : ℝ) + a' + 1) := by linarith only [c₂, w319233, c₆, w781218, w657319]
    have h₄ := mul_le_mul_of_nonneg_right w437290 w177481
    linarith only [w169087, h₁, h₃, h₄, c₂, w319233, c₆, w781218, w657319]

end w439130.w611278
