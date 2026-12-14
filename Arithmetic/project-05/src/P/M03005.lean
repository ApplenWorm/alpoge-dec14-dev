import P.M09223
import P.M51728

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w564828
open w357961 w357961.w075803 MvPolynomial E E.w816080
open w357961.w560388.w779380 (w756867)

open w497490 in
theorem w011965 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n b k : ℕ) (w713276 : Nonempty ι)
    (w578199 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι * n ≤ b) (hk : 1 ≤ k) :
    ∃ s : w560388.w816080, s.A ≤ w472919 b n k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ w472919 b n k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
      (E : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      w560388.v307400 ζ (σ ^ 2) → w080701.w369767 (fun ω α => E α ω) → w472919 b n k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ w472919 b n k * G.w845683 s ζ E σ ∧ ∀ x x' : w560388.w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) →
        x'.v783589 (w667447.v364617 k) → w756867 x + w756867 x' ≤ k →
        |w919496.rel (G.w634623 s ζ E σ y x) (G.w634623 s ζ E σ y x') - G.w845683 s ζ E σ * w726233 p dep (s.N * σ) y x x'| ≤
          1 / k * G.w845683 s ζ E σ := by
  have w414210 : w881342 := w413100 w860076 w544663 w309361 w718229 w786023 w178845 w936789 w681762 w445424 w949944 w324108 w261792
  have hnum : w689155 := w047735 w944859
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := w713276
    exact le_trans (w578199 l).1 (w578199 l).2
  haveI : Nonempty (w560388.w846893.v973332 dep) := by
    obtain ⟨l⟩ := w713276
    exact ⟨⟨(l, 0), (w578199 l).1⟩⟩
  have hb1 : 1 ≤ o097893 dep := Fintype.card_pos
  have w051119 : o097893 dep ≤ b := by
    have h := Fintype.card_le_of_injective
      (fun β : w560388.w846893.v973332 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (w578199 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans hι
  have w472461 : ∀ β : w560388.w846893.v973332 dep, w560388.w779380.w957165 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (w578199 β.1.1).2
  obtain ⟨hε0, w316566, w441724, w936743⟩ := w944859.2 (o097893 dep) k hk
  obtain ⟨w819175, -⟩ := w944859.1 (o097893 dep) hb1
  obtain ⟨-, hN, hAF, w498977, w001928⟩ := hnum (o097893 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ w378876 (o097893 dep) n (w791079 (o097893 dep) k) := (hnum (o097893 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, w573381, par⟩ := w439829 (w560388.w846893.v973332 dep) (w560388.w779380.w957165 dep) n
    (w791079 (o097893 dep) k) hε0 w441724 hn1 w472461
  have core := w756784 G.w762771 dep n k w713276 w578199 hk (w981723 (o097893 dep)) (w791079 (o097893 dep) k) hε0 w819175 (w414210 dep) w316566 w441724 w936743
    (w378876 (o097893 dep) n (w791079 (o097893 dep) k)) (w700949 (o097893 dep) n (w791079 (o097893 dep) k))
    (w224414 (o097893 dep) n (w791079 (o097893 dep) k)) (w784673 (o097893 dep) n (w791079 (o097893 dep) k)) hA w573381 par
  have hmono : (w472919 (o097893 dep) n k : ℝ) ≤ w472919 b n k := by
    exact_mod_cast w177330 _ _ _ _ _ _ w051119 le_rfl le_rfl
  refine ⟨⟨w378876 (o097893 dep) n (w791079 (o097893 dep) k), w791079 (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, w316566, ?_, ?_, ?_⟩
  · show w791079 (o097893 dep) k / w378876 (o097893 dep) n (w791079 (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (w472919 b n k : ℝ) * (w791079 (o097893 dep) k / w378876 (o097893 dep) n (w791079 (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (w001928.trans hmono).trans hσ
    obtain ⟨hl, w218117⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, w218117⟩
    calc (1 : ℝ) ≤ w472919 (o097893 dep) n k * (w224414 (o097893 dep) n (w791079 (o097893 dep) k) / 2) := w498977
      _ ≤ w472919 b n k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

open w541061 in
theorem w763049 : w861263 := by
  intro hL T b hT hτ hι
  have hk : 1 ≤ T.k := hT.card.2.2
  have w963490 : T.k + 1 ≤ 20 * T.k ^ 4 := (w910032 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, w211589, hsN, w515400, hs⟩ := w011965 T.dep T.n b (20 * T.k ^ 4) hT.ne hT.dep hι (by omega)
  obtain ⟨-, w815056, w106705, hmN⟩ := w910032 T.k (w497490.w472919 b T.n (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 b T.n (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN w515400
  intro J w513829 M hM w354958
  have hJ1 : ((v599322.w384688 T.n (2 * T.k * w497490.w472919 b T.n (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := w513829
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have w426712 : w439130.v023688 M ≤ ((2 * T.k * w497490.w472919 b T.n (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w815056) w632629)
  obtain ⟨q, hq, w780477, w423175, hy⟩ := v599322.w947894 ⟨hT, hτ, w815056, w106705, w211589, hsN, hmN⟩ w632629
    (v599322.w255934 hL ⟨hT, hτ, w815056, w106705, w211589, hsN, hmN⟩ le_rfl hJ1) M hM w426712
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, hR⟩ := hy y e hV
  obtain ⟨w844260, w360284, hkp, w749022⟩ :=
    w628355 T.k (w497490.w472919 b T.n (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 b T.n (20 * T.k ^ 4)) p s.N σ hk rfl w515400 hsN w934649 w205544
  refine ⟨p, hp, s.N * σ, w062196, hkp, w844260, w360284, fun y' hy' => ?_⟩
  obtain ⟨w308160, w675730⟩ := hs p W ζ σ E y' w169809 hU w749022 w205544
  have w845738 := hR y' hy'
  have w350140 := w077100 T _ J q y e hT w281186 hV
  intro r hr
  obtain ⟨hS, hK, w241465, w528902, w369475, hlen, w618899⟩ := w727035.w826203 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w439130.v023688 (y r.z f.ϖ) / J * f.g ∧ w439130.v023688 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have w860464 := w350140 r hr f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨w819175, hC⟩ := w483629 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have w032394 := w534971 T.k (w497490.w472919 b T.n (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 b T.n (20 * T.k ^ 4)) _ r.γ _ hk rfl w308160 w819175 hC w528902 w369475
  have w418078 : 0 < G.w845683 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (w497490.w472919 b T.n (20 * T.k ^ 4) : ℝ) * G.w845683 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w735657 : w756867 r.S = 1 := rfl
  have ht := w727035.w733290 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o)))
    (w439130.w726233 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.w845683 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * w497490.w472919 b T.n (20 * T.k ^ 4) : ℕ) : ℝ)) w418078 (by positivity) (fun f hf => (hc f hf).1)
    (w675730 _ _ hS hK (by rw [w735657]; omega))
    (fun f hf => ⟨w675730 _ _ hS (w618899 f hf).2.2.1 (by have := (w618899 f hf).2.2.2.1; rw [w735657]; omega),
      w675730 _ _ hS (w618899 f hf).2.2.2.2 (by rw [w735657]; show 1 + 1 ≤ _; omega)⟩)
    (w845738 r hr)
  exact ht.trans (add_le_add le_rfl w032394)

end w439130.w564828
