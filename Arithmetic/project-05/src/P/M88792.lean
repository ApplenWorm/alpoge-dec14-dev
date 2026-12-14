import P.M69823
import P.M99170
import P.M30708
import P.M55848
import P.M90600
import P.M73564
import P.M65696
import P.M14770

namespace w439130.E.w816080
def w261680 (a k : ℕ) : ℕ := w967671 a (2 * k * w497490.w472919 (a ^ 2) a (20 * k ^ 4))
def w742028 (k : ℕ) : ℕ := (w261680 (5 * k ^ 2) (w949381.w468242 k) + 1) * w949381.w468242 k
end w439130.E.w816080

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 MvPolynomial
open w357961.w560388.w779380 (w756867)

open w497490 in
theorem w700763 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (w713276 : Nonempty ι)
    (w578199 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : w560388.w816080, s.A ≤ w472919 (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ w472919 (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
      (E : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      w560388.v307400 ζ (σ ^ 2) → w080701.w369767 (fun ω α => E α ω) → w472919 (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ w472919 (a ^ 2) a k * G.w845683 s ζ E σ ∧ ∀ x x' : w560388.w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) →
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
  have w051119 : o097893 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : w560388.w846893.v973332 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (w578199 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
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
  have hmono : (w472919 (o097893 dep) n k : ℝ) ≤ w472919 (a ^ 2) a k := by
    exact_mod_cast w177330 _ _ _ _ _ _ w051119 hn le_rfl
  refine ⟨⟨w378876 (o097893 dep) n (w791079 (o097893 dep) k), w791079 (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, w316566, ?_, ?_, ?_⟩
  · show w791079 (o097893 dep) k / w378876 (o097893 dep) n (w791079 (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (w472919 (a ^ 2) a k : ℝ) * (w791079 (o097893 dep) k / w378876 (o097893 dep) n (w791079 (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (w001928.trans hmono).trans hσ
    obtain ⟨hl, w218117⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, w218117⟩
    calc (1 : ℝ) ≤ w472919 (o097893 dep) n k * (w224414 (o097893 dep) n (w791079 (o097893 dep) k) / 2) := w498977
      _ ≤ w472919 (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem w279009 (M : ℕ) {n n' : ℕ} (h : n ≤ n') : w468998 M n ≤ w468998 M n' := by
  unfold w468998 w355463 w188202 w333408 w487940
  gcongr <;> norm_num

open w541061 in
theorem w218789 (st : w836271) {T : w673368} {s : w560388.w816080} {m a : ℕ} {J : ℝ} (hH : v724991 T s m)
    (hn : T.n ≤ a) (w513829 : (w967671 a m : ℝ) ≤ J) : w203720 T s m (w967671 a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (w787507 hH).2.2.1
  have w456038 : 1 ≤ w468998 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold w468998; omega)
  have mono : w967671 T.n m ≤ w967671 a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (w279009 2000 hn) 2))
  have hF : w436298 T s m (w967671 a m) J := w252913 G.w148654 w763812 st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) w513829)
  have w168678 := w727035.w810399 w727035.w734330
  have w422018 := w572507 w168678 w637066 w013403 w038118 w750376 w831984 w727035.w826203
  have hPl := w412570 w168678 w422018 w038118 w013403 w750376 w831984 w727035.w826203 w727035.w531168
  have hR : w371437 := w317327 hPl w727035.w734330 w038118 w013403 w750376 w727035.w303509 w727035.w525536 w831984
    w727035.w826203 w727035.w531168
  have w181890 : w177130 := w727035.w701098 w992396 w763812.w395860 w436355
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) w513829
  have hT := hH.wf
  intro M hM w354958
  obtain ⟨q, hq, w780477, w423175, w566506⟩ := hF M hM w354958
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := w566506 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, w418967⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, fun y' hy' => ?_⟩
  have h0 := w732879 T _ J q y e p y' hT hV hy'
  have hrd := w181890 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (w418967 y' hy')
  have w350140 := w077100 T _ J q y e hT w281186 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have w693142 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, w528902, w369475, hlen, w618899⟩ := w727035.w826203 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w439130.v023688 (y r.z f.ϖ) / J * f.g ∧ w439130.v023688 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have w860464 := w350140 r hr f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨w819175, hC⟩ := w483629 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, w367731⟩ := hrd r hr
  have ht := w915868 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 w367731 w693142
  have he := w739605 T.k m _ r.γ s.N hk hH.k hH.w098071 w819175 hC w528902 w369475
  exact ht.trans (add_le_add le_rfl he)

open w541061 in
theorem w223150 (st : w836271) {T : w673368} {a : ℕ} (hT : T.v855993) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : w555833 T (w261680 a T.k) (w261680 a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have w963490 : T.k + 1 ≤ 20 * T.k ^ 4 := (w910032 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, w211589, hsN, w515400, hs⟩ := w700763 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, w815056, w106705, hmN⟩ := w910032 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN w515400
  intro J w513829 M hM w354958
  have hJ1 : ((w967671 a (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := w513829
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have w426712 : w439130.v023688 M ≤ ((2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w815056) w632629)
  obtain ⟨q, hq, w780477, w423175, hy⟩ := w218789 st ⟨hT, hτ, w815056, w106705, w211589, hsN, hmN⟩ hn hJ1 M hM w426712
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, hR⟩ := hy y e hV
  obtain ⟨w844260, w360284, hkp, w749022⟩ :=
    w628355 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl w515400 hsN w934649 w205544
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
  have w032394 := w534971 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl w308160 w819175 hC w528902 w369475
  have w418078 : 0 < G.w845683 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.w845683 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w735657 : w756867 r.S = 1 := rfl
  have ht := w727035.w733290 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o)))
    (w439130.w726233 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.w845683 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) w418078 (by positivity) (fun f hf => (hc f hf).1)
    (w675730 _ _ hS hK (by rw [w735657]; omega))
    (fun f hf => ⟨w675730 _ _ hS (w618899 f hf).2.2.1 (by have := (w618899 f hf).2.2.2.1; rw [w735657]; omega),
      w675730 _ _ hS (w618899 f hf).2.2.2.2 (by rw [w735657]; show 1 + 1 ≤ _; omega)⟩)
    (w845738 r hr)
  exact ht.trans (add_le_add le_rfl w032394)

open w949381 w735106 in
theorem w013891 (st : w836271) : w059615 w742028 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M w513829 hτ w618899 hM w354958
  have w578897 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := w041588 w670335 ι κ φ n s k hι hκ hφ hn hnk hs
  have w786317 : 1 ≤ w468242 k := le_trans w578897 hk.le
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) w786317) w513829
  obtain ⟨x, hA, hG, -⟩ := w301847 ι φ s k hι hφ w578897 hs g τ γ (fun j f => v023688 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((w618899 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) w281186.le, by
      rw [div_le_iff₀ w281186]; linarith [((w618899 j hj).1 f).2.2.2]⟩, (w618899 j hj).2.2.1, (w618899 j hj).2.2.2⟩)
  have hM' : v023688 M ≤ ((w834666 ι κ φ n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  have w632629 : ((w261680 (5 * k ^ 2) (w834666 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ w513829
    exact_mod_cast (show w261680 (5 * k ^ 2) (w468242 k) ≤ w742028 k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ w786317))
  have card : Fintype.card (w534253 ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := w223150 st (hwf x) (w053833 ι κ φ n s k x w578897) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J w632629 M hM hM'
  refine ⟨q, hq, w780477, w423175, ?_⟩
  intro y e ρ w446436 hρ w294486
  obtain ⟨p, hp, N, w062196, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (w883166 w136027 w670335 ι κ φ n s k hι hκ hφ hn hnk hs (w261680 (5 * k ^ 2) (w468242 k)) J pl w g τ γ M q y e ρ x w513829 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1⟩) w780477 w446436 (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, w062196, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => w062196 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, w157548⟩ := w399896 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) w294486 hz
  exact w064530 v452230 w250032 w055321 v799816 (w936489 w055321 w670335 w972435 w039961 w479726 w798603 w538717) w564439 w670335 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (w491099 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => v023688 (w565859 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => v023688 (w i f) / J)
    (fun c => ⟨(hρ c).1.1, w157548 c⟩) (fun j _ f => by rw [totalDegree_X]; exact w578897) hkp w844260 w360284
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (w927163 _ hrep) hA

end w439130.E.w816080
