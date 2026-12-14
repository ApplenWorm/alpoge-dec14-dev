import P.M09808
import P.M44677
import P.M50120

noncomputable section

namespace w439130.w902588.Pair

open Module IntermediateField
open scoped NNReal

theorem w478500 {g k n s h m w488808 : ℝ} (hg : 10 ^ 20 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) (hm : h + 2 ≤ k * m)
    (hm0 : 0 ≤ m) (hka : w488808 ≤ 20 * h) (hn : 400 * g ≤ n) (hs : s ≤ 399 * g) (hn' : n ≤ 2 * s)
    (H : -(100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n) + (n - s) * m ≤ n * (200 * w488808 / (2 * g - 2))) :
    g ≤ 10 ^ 30 * k := by
  have w586492 : 0 < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  have g2 : 2 ≤ g := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have e1 : 200 * w488808 / (2 * g - 2) ≤ 4000 * h / g := div_le_div₀ (by positivity) (by linarith) w586492 (by linarith)
  have e2 : n / g ≤ 800 := by rw [div_le_iff₀ w586492]; linarith
  have w694113 : g * m ≤ n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) := by
    have a1 : g * m ≤ (n - s) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have a2 : n * (200 * w488808 / (2 * g - 2)) ≤ n * (4000 * h / g) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have a3 : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) =
        100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n + n * (4000 * h / g) := by field_simp; ring
    linarith
  have w033666 : g * m ≤ 10 ^ 30 * (h + 2) := by
    have : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) ≤ 800 * (4 * 10 ^ 22 * h + 20100 + 4000 * h) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  have w574061 : g * (h + 2) ≤ 10 ^ 30 * k * (h + 2) := by
    have := mul_le_mul_of_nonneg_left hm w586492.le
    have := mul_le_mul_of_nonneg_left w033666 hk
    nlinarith
  exact le_of_mul_le_mul_right w574061 (by linarith)

theorem w554378 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : v885827 b ν W) {v : V} (w573381 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, rfl, he⟩ := h
  obtain ⟨a, rfl⟩ := w430315.v361618 v w573381
  rw [he a, pos_iff_ne_zero]
  refine fun hz => h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := hz ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(Valuation.zero_iff b).1 (le_zero_iff.1 this), zero_smul]

theorem w823173 : w228006 := by
  intro cl al bu w613781 co two twist choose cut conj w605533 diag dual w514501 L Ω F _ _ _ _ _ _ t hb h2 C hg r d₀ d a₀ a hS hσ
  obtain ⟨h0, hka, hV, hint⟩ := co L Ω F t hb h2 C hg r d₀ d a₀ a hS
  obtain ⟨-, -, -, w624778⟩ := w613781 L Ω F t hb h2 C
  obtain ⟨w817391, h1, w713276⟩ := choose L Ω t hb C.N
  obtain ⟨σ, w495259, hm⟩ := w713276 fun h => by linarith [h1 h]
  obtain ⟨F', _, _, _, X', j, hj, hg', hR⟩ := twist Ω F C.X σ.toRingEquiv
  obtain ⟨ν', w895881, w462571⟩ := w514501 L Ω F t hb h2 C σ F' j w495259 hj
  obtain ⟨e, w429416, w162504, hef, w682459⟩ := dual L Ω F t hb h2 C r d₀ d a₀ a hS
  have hb2 := bu L Ω F t hb h2 C
  have w222759 := al.mean L Ω t hb
  have heR : ∀ i, e i ∈ C.X.R 2 0 := fun i => by simpa [Pi.single_apply] using (w682459 (Pi.single i 1)).1
  have T := (w895881 2 le_rfl r e w429416 heR hef).1
  obtain ⟨hD, hD0⟩ := diag L Ω t hb C.N σ F F' r _ _ _ e T fun b c i => by
    obtain ⟨w087246, w105579, w358612⟩ := w682459 c
    exact (w358612 i ▸ hint b i _ w087246 w105579).trans ((hb2 2 le_rfl).2.2.2.1 b _ w087246).1
  set D := Submodule.span Ω (Set.range fun i => (e i, j.toAddEquiv (e i))) with w134855
  have w862095 := (conj L Ω t hb C.N σ F F' r _ _ _ e T).1
  have w348618 : D ≤ both Ω j.toAddEquiv e := by
    rw [w134855, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  have w838079 := (al.degree L Ω t hb (F × F') F F).sub _ _ _ (w605533 L Ω t hb C.N σ F F' r _ _ _ e T).1 w348618
  have w378662 : finrank Ω D = r := by
    have : LinearIndependent Ω fun i => (e i, j.toAddEquiv (e i)) := .of_comp (LinearMap.fst Ω F F') w429416
    rw [w134855, finrank_span_eq_card this, Fintype.card_fin]
  set g := w236986 Ω F with w799495
  have w939040 : (10 : ℝ) ^ 20 ≤ g := by exact_mod_cast hg
  have w586492 : (0 : ℝ) < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  obtain ⟨U, hU, hc, w611627⟩ := (cut L Ω t hb _ _ D w838079).1 (200 * (2 * 10 ^ 18 * C.N.v745273 + 1) / g) (1 / g)
    (by positivity) (by positivity) hD0
  have w784771 : 200 * r ≤ 200 * finrank Ω U + g := by
    have e1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one w586492]; linarith [show (1 : ℝ) < 10 ^ 20 by norm_num]
    rw [w378662, div_mul_eq_mul_div, div_le_iff₀ w586492] at hc
    rw [← w162504] at hV
    have e2 : (2 * 10 ^ 18 * C.N.v745273 + 1) * (200 * ((r : ℝ) - finrank Ω U)) ≤ (2 * 10 ^ 18 * C.N.v745273 + 1) * g := by
      refine le_trans (le_of_eq (by ring)) (hc.trans (mul_le_mul_of_nonneg_right (by linarith) w586492.le))
    have w694113 := le_of_mul_le_mul_left e2 (by positivity)
    have : (200 : ℝ) * r ≤ 200 * finrank Ω U + g := by linarith
    exact_mod_cast this
  have w513829 : w552288 C.X X' g U := by
    refine ⟨⟨rfl, hg'⟩, ⟨fun ψ => ?_⟩, hU.trans ?_, fun u hu h => ?_⟩
    · obtain ⟨c, w133564, hc'⟩ := w495259
      refine hc' (hσ σ (j.trans ψ.symm.toRingEquiv) (fun c => ?_) c w133564)
      simp [hj]
    · rw [w134855, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨heR i, (hR 2 _).1 (heR i)⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hU hu)
      have : ∀ i, c i = 0 := by
        rcases h with h | h
        · exact Fintype.linearIndependent_iff.1 w429416 c (by simpa [Prod.fst_sum] using h)
        · exact Fintype.linearIndependent_iff.1 w862095 c (by simpa [Prod.snd_sum] using h)
      simp [this]
  have hcard := hS.card
  have hrank := two Ω F F' C.X X' g U w513829 (g / 100) (by omega) (by omega) (by omega)
  obtain ⟨s, f, hfi, w596599, hff, hle, hN⟩ := w462571 r e U _ w429416 heR hef (hU.trans w348618) w611627 99
  rw [show (2 : ℤ) * (((99 : ℕ) : ℤ) + 1) = 200 by norm_num] at w596599 hN
  rw [show 99 + 1 = 100 from rfl] at hle hN
  generalize (U ^ 100 : Submodule Ω (F × F')) = J at hle hN hrank
  have T' := (w895881 200 (by norm_num) s f hfi (fun i => w596599 ▸ Submodule.subset_span ⟨i, rfl⟩) hff).1
  obtain ⟨hPa, -, hP⟩ := w605533 L Ω t hb C.N σ F F' s _ _ _ f T'
  obtain ⟨hν, w441161, -, hcmp, -⟩ := hb2 200 (by norm_num)
  have g1 : (0 : ℝ) < 2 * g - 2 := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have key := hP _ hle (200 * C.w488808 / (2 * g - 2)) fun v w573381 w961853 => by
    rw [w596599] at w573381
    have dl := al.degree L Ω t hb F F F
    have m1 : w525959 (C.hat 200) v ≤ w525959 (C.ν 200) v := w222759.w327158.mono w222759.both (dl.line _ _ v w441161 w573381 w961853).1
      (dl.line _ _ v hν w573381 w961853).1 fun b => w599189 (w554378 (hν.1 b) w573381 w961853) (hcmp b v w573381).1
    have w066881 := w624778 200 (by norm_num) v w573381 w961853
    rw [le_div_iff₀ g1]
    push_cast at w066881
    nlinarith
  have hbot := hN ⊥ bot_le
  rw [(cut L Ω t hb _ _ _ hPa).2.2.2, finrank_bot] at hbot
  have hs : (s : ℤ) ≤ 399 * g := by
    have e1 : ((200 : ℤ) • C.X.K + 0).v957260 = 200 * (2 * g - 2) := by rw [add_zero, v211053.w276862, cl.w350606]
    have e2 := cl.w556807 Ω F ((200 : ℤ) • C.X.K + 0) (by rw [e1]; omega)
    have w694113 : finrank Ω (C.X.R 200 0) = s := by rw [← w596599, finrank_span_eq_card hfi, Fintype.card_fin]
    rw [e1, show finrank Ω (w169090 Ω ((200 : ℤ) • C.X.K + 0)) = s from w694113] at e2
    omega
  have hn' : finrank Ω J ≤ 2 * s := by
    have e1 : both Ω j.toAddEquiv f ≤ .span Ω (Set.range (Sum.elim (fun i => (f i, 0)) fun i => (0, j (f i)))) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
      obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨Sum.elim c c', by
        simp [Fintype.sum_sum_type, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩
    have := Module.Finite.span_of_finite Ω
      (Set.finite_range (Sum.elim (fun i => ((f i, 0) : F × F')) fun i => (0, j (f i))))
    refine (Submodule.finrank_mono (hle.trans e1)).trans ((finrank_range_le_card _).trans ?_)
    simp [two_mul]
  have hm0 : 0 ≤ v463997 (w824133 C.N σ) := w222759.w327158.nonneg _ (w817391 σ w495259) fun b => by
    unfold w824133
    split_ifs
    exacts [(w222759.w405995 C.N b).1.le, le_rfl]
  have fin := w478500 (n := finrank Ω J) (s := s) w939040 (Nat.cast_nonneg _) h0 hm hm0 hka
    (by exact_mod_cast hrank) (by exact_mod_cast hs) (by exact_mod_cast hn') (by
      push_cast at hbot key
      linarith)
  exact_mod_cast fin

end w439130.w902588.Pair
