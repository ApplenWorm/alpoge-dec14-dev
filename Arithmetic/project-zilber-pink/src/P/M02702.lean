module
public import P.M68006
public import P.M91243
public import P.M94233
public import P.M16074
public import P.M09614
public import P.M85450
public import P.M70089

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w940195

theorem w257152 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi')
      (w788604 : L ≃ₐ[ℚ] L), (w788604 = σ ∨ w788604 = 1) → w440013 (g := g) a x y w788604 lo hi →
      hi ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 → ∀ w644487 : ℝ, g.β ≤ w644487 → w644487 ≤ lo' → lo ≤ lo' →
      hi' ≤ w644487 * w998438 p → hi' ≤ hi * w998438 p →
    ∃ w488775 : w022412 I w788604, w488775.D.lo = lo ∧ w488775.D.hi = hi ∧ w488775.E.lo = w644487 ∧ w488775.E.hi = hi' := by
  obtain ⟨c₂, hc₂, hR⟩ := w785946 hH
  refine ⟨c₂, hc₂, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X x y lo hi pos α₀ lo' hi' I w788604 w920691 w313416 hD w644487
    w962641 w670203 hlo w400209 w238992
  have w009678 : 2 ≤ c := by omega
  obtain ⟨hΓ, w146387, w869645, w268380⟩ := w209259 K
  have w533739 : (100 : ℝ) ≤ w465045 := K.w509209
  have w043539 : (1 : ℝ) ≤ w465045 := by linarith
  have w414016 : w465045 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ w043539 (by norm_num)
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w944431 : (2 : ℝ) ≤ sc.T := by linarith
  have hβ : 0 < g.β := g.w751549
  have w971163 : 0 < lo := lt_of_lt_of_le hβ I.w406919
  have w036062 : 0 < w644487 := lt_of_lt_of_le hβ w962641
  have w973029 : sc.T ^ 2 = w465045 ^ 60 := by rw [K.T_eq, ← pow_mul]
  have w785646 : hi ≤ g.β * sc.T ^ 2 := by
    calc hi ≤ g.β * w465045 ^ 2 := I.w518708
      _ ≤ g.β * w465045 ^ 60 := by gcongr <;> first | exact w043539 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [w973029]
  have w589851 : hi' ≤ g.β * sc.T ^ 2 := by
    calc hi' ≤ hi * w998438 p := w238992
      _ ≤ (g.β * w465045 ^ 2) * w465045 := by
          gcongr <;> first | exact I.w518708 | exact w869645 | linarith [I.lo_le] | linarith
      _ = g.β * w465045 ^ 3 := by ring
      _ ≤ g.β * w465045 ^ 60 := by gcongr <;> first | exact w043539 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [w973029]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
    have : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) w944431
    linarith
  have w451589 : (0 : ℝ) ≤ (w147085 p : ℝ) ^ w852458 p := by positivity
  obtain ⟨C, w464974, w849597, c₀, ul, w355501, hcard, w585466, w990578, hτ, w115161⟩ := w053371 K
  have w559366 : (Fintype.card C : ℝ) = (w147085 p : ℝ) ^ w852458 p := by rw [w585466]; push_cast; rfl
  have w815355 : (w340002 y : ℝ) * sc.T ^ c ≤ w340002 x :=
    le_trans (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) I.ratio
  have w813904 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ w857782)
  obtain ⟨w696289, w886503⟩ := w323032.w908485 K (c := c) hcF w009678 I.ok (by linarith [I.card]) I.w405995 I.hxy w815355 w788604
    le_rfl w813904 (w014982 w313416) (w150886 w313416 w857782 I.w406919 le_rfl (Or.inr rfl)) (w667492 w313416)
  have w280131 : w696289.w875043 lo hi := w414789 w886503 w313416
  have w283886 : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ w971163, w559366]
    calc hi ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 := hD
      _ = (w147085 p : ℝ) ^ w852458 p * (1 / 2) * lo := by ring
      _ ≤ (w147085 p : ℝ) ^ w852458 p * (1 - 1 / sc.T) * lo := by gcongr
  have w051373 : w696289.τ = σ ∨ w696289.τ = 1 := by rw [w886503.1]; exact w920691
  obtain ⟨D, w231694, -, w797468, w096345, w394452, w331258⟩ := hR c hc w sc g K.w654594 (w130799 x y) (w378841 w w340002 x y)
    (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y) w696289 ∅ (by simp) p lo hi I.w406919 I.lo_le w785646 w280131 C w283886 c₀ ul w355501
    hcard w990578 (hτ _ w051373).1 (hτ _ w051373).2 w115161
  obtain ⟨w056819, hSE, w423114⟩ := w476666 K hcF w009678 I hlo
  have w551371 : w056819.w875043 w644487 hi' := fun m μ hm => ⟨le_trans w670203 (w423114 m μ hm).1, (w423114 m μ hm).2⟩
  have w412398 : lo' ≤ hi' := w532891 K I
  have w651387 : hi' / w644487 ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ w036062, w559366]
    calc hi' ≤ w644487 * w998438 p := w400209
      _ ≤ w644487 * ((w147085 p : ℝ) ^ w852458 p / 2) := by gcongr; linarith
      _ = (w147085 p : ℝ) ^ w852458 p * (1 / 2) * w644487 := by ring
      _ ≤ (w147085 p : ℝ) ^ w852458 p * (1 - 1 / sc.T) * w644487 := by gcongr
  have w355395 : w056819.τ = σ ∨ w056819.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, w533578, -, w836071, w710680, w724478, w462166⟩ := hR c hc w sc g K.w654594 (w130799 x y) (w378841 w w340002 x y)
    (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y) w056819 ∅ (by simp) p w644487 hi' w962641 (le_trans w670203 w412398) w589851 w551371 C
    w651387 c₀ ul w355501 hcard w990578 (hτ _ w355395).1 (hτ _ w355395).2 w115161
  obtain ⟨w910697, w167635, hz⟩ := K.good ν w340002 pos I.w585944 (K.w858108 fun α => I.ok.2 (pos α))
  have w376249 : Function.Injective (Function.update pos α₀ y) := by
    intro u v huv
    by_cases hu : u = α₀ <;> by_cases w573381 : v = α₀
    · rw [hu, w573381]
    · subst hu
      rw [Function.update_self, Function.update_of_ne w573381] at huv
      exact absurd ⟨v, huv.symm⟩ I.w293381
    · subst w573381
      rw [Function.update_self, Function.update_of_ne hu] at huv
      exact absurd ⟨u, huv⟩ I.w293381
    · rw [Function.update_of_ne hu, Function.update_of_ne w573381] at huv
      exact I.w585944 huv
  obtain ⟨w457508, w575759, hz'⟩ := K.good ν w340002 (Function.update pos α₀ y) w376249 (K.w858108 fun α => I.ok.2 _)
  let w488775 : w022412 I w788604 :=
    { C := C
      w888517 := w585466
      D := D
      hD := by rw [w231694]; exact w886503
      E := E
      hE := by rw [w533578]; exact hSE
      w849215 := by rw [w724478, w394452]
      w691220 := by rw [w462166, w331258]
      w910697 := w910697
      w037473 := w167635
      w542415 := hz
      w457508 := w457508
      w251760 := w575759
      w573846 := hz' }
  exact ⟨w488775, w797468, w096345, w836071, w710680⟩

end w940195

theorem w165722 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'),
      w440013 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * w998438 p →
      hi * w998438 p ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 →
    ∃ w488775 : w022412 I σ, w488775.D.lo = lo ∧ w488775.D.hi = hi ∧ w488775.E.lo = Real.exp g.η * hi ∧ w488775.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := w940195.w257152 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X x y lo hi pos α₀ lo' hi' I w313416 h1 h2 h3
  obtain ⟨-, w146387, -, -⟩ := w940195.w209259 K
  have hβ : 0 < g.β := g.w751549
  have w971163 : 0 < lo := lt_of_lt_of_le hβ I.w406919
  have w094699 : 0 < hi := lt_of_lt_of_le w971163 I.lo_le
  have hη : 0 < g.η := g.w890138
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have w689903 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hee : Real.exp g.η * Real.exp (-g.η) = 1 := by rw [← Real.exp_add]; simp
  have w885365 : 0 < lo' := by
    by_contra hn
    push_neg at hn
    have : Real.exp (-g.η) * lo' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    linarith
  have w465367 : hi ≤ hi * w998438 p := le_mul_of_one_le_right w094699.le w146387
  have w298783 : Real.exp g.η * hi ≤ lo' := by
    calc Real.exp g.η * hi ≤ Real.exp g.η * (Real.exp (-g.η) * lo') := by gcongr
      _ = lo' := by rw [← mul_assoc, hee, one_mul]
  refine H c hc cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' I σ (Or.inl rfl) w313416
    (le_trans w465367 h3) (Real.exp g.η * hi) ?_ w298783 ?_ ?_ h2
  · calc g.β ≤ hi := le_trans I.w406919 I.lo_le
      _ ≤ Real.exp g.η * hi := le_mul_of_one_le_left w094699.le he1
  · calc lo ≤ hi := I.lo_le
      _ ≤ Real.exp (-g.η) * lo' := h1
      _ ≤ lo' := mul_le_of_le_one_left w885365.le w689903
  · calc hi' ≤ hi * w998438 p := h2
      _ ≤ Real.exp g.η * hi * w998438 p := by gcongr; exact le_mul_of_one_le_left w094699.le he1

theorem w690574 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'),
      w440013 (g := g) a x y 1 lo hi → lo ≤ lo' → w998438 p * hi ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * w998438 p →
    ∃ w488775 : w022412 I 1, w488775.D.lo = lo ∧ w488775.D.hi = hi ∧ w488775.E.lo = lo' ∧ w488775.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := w940195.w257152 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X x y lo hi pos α₀ lo' hi' I w313416 h1 h2 h3
  obtain ⟨-, w146387, -, -⟩ := w940195.w209259 K
  have hβ : 0 < g.β := g.w751549
  have w971163 : 0 < lo := lt_of_lt_of_le hβ I.w406919
  have w094699 : 0 < hi := lt_of_lt_of_le w971163 I.lo_le
  have w307765 : 0 ≤ w998438 p := by linarith
  have w689903 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [g.w890138])
  have w824960 : hi' ≤ lo * w998438 p := by
    calc hi' ≤ Real.exp (-g.η) * lo * w998438 p := h3
      _ ≤ 1 * lo * w998438 p := by gcongr
      _ = lo * w998438 p := by ring
  refine H c hc cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' I 1 (Or.inr rfl) w313416
    (le_trans (le_mul_of_one_le_left w094699.le w146387) h2) lo' (le_trans I.w406919 h1) le_rfl h1 ?_ ?_
  · exact le_trans w824960 (by gcongr)
  · exact le_trans w824960 (by gcongr; exact I.lo_le)

end w883580.Field.v690086.w993584
