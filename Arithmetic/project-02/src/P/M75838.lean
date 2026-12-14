import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.w712604

open Module w902588
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem w759210 (e e' : Fin ρ → Ω) : up F (e + e') = up F e + up F e' := by
  ext <;> simp [up]

theorem w642625 (c : Ω) (e : Fin ρ → Ω) : up F (c • e) = algebraMap Ω F c • up F e := by
  ext <;> simp [up, Algebra.smul_def]

theorem w972818 : up F (0 : Fin ρ → Ω) = 0 := by
  ext <;> simp [up]

def v347419 (d : Finset (w702225 Ω F ρ)) : Finset F := (d ×ˢ d).image fun p => p.1.g.2 * p.2.s

def w310956 (E : Ext Ω F ρ r) (d : Finset (w702225 Ω F ρ)) : Finset (F × F) :=
  (d ×ˢ d).image fun p => p.1.s • v231836 E.a E.X.D p.2.φ

theorem w903637 (E : Ext Ω F ρ r) (d : Finset (w702225 Ω F ρ)) :
    (w310956 E d : Set (F × F)) = {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • v231836 E.a E.X.D i''.φ} := by
  ext ω
  simp only [w310956, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

omit [Field Ω] [Algebra Ω F] in
theorem w460920 (V : ValuationSubring F) {d : Finset (w702225 Ω F ρ)} (hd : d.Nonempty) :
    (v347419 d).sup V.valuation = v458770 d V * w592866 d V := by
  obtain ⟨i, hi, hi'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  obtain ⟨j, hj, hj'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  have e1 : v458770 d V = V.valuation i.g.2 := hi'
  have e2 : w592866 d V = V.valuation j.s := hj'
  rw [v347419, Finset.sup_image, e1, e2]
  refine le_antisymm (Finset.sup_le fun p hp => ?_) ?_
  · rw [Finset.mem_product] at hp
    simp only [Function.comp_apply, map_mul]
    exact mul_le_mul' (hi' ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hp.1)
      (hj' ▸ Finset.le_sup (f := fun i => V.valuation i.s) hp.2)
  · rw [← map_mul]
    exact Finset.le_sup (f := V.valuation ∘ fun p : w702225 Ω F ρ × w702225 Ω F ρ => p.1.g.2 * p.2.s) (b := (i, j))
      (Finset.mem_product.2 ⟨hi, hj⟩)

theorem w793681 {V : ValuationSubring F} {U : Submodule V (w467740 F ρ)} {u : F} (hu : u ≠ 0)
    (hU : ∀ j, u • up F (Pi.single j (1 : Ω)) ∈ U) (v : Fin ρ → F) (w573381 : ∀ j, v j / u ∈ V) :
    ((v, 0) : w467740 F ρ) ∈ U := by
  have e : ((v, 0) : w467740 F ρ) = ∑ j, (v j / u) • (u • up F (Pi.single j (1 : Ω))) := by
    refine Prod.ext (funext fun l => ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp [up, Pi.single_apply]
      field_simp
    · rw [Prod.snd_sum]
      simp [up]
  rw [e]
  exact U.sum_mem fun j _ => w738408 (w573381 j) (hU j)

theorem w112340 {b₀ : Valuation Ω ℝ≥0} {d : Finset (w702225 Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) = ⊤)
    {U : Submodule V (w467740 F ρ)} (u : F) (hU : ∀ e ∈ v142819 b₀ d, u • up F e ∈ U) (e : Fin ρ → Ω) :
    u • up F e ∈ U := by
  obtain ⟨⟨i₀, hi₀, hc₀⟩, w217862⟩ := hadm
  obtain ⟨m, hm, hmax⟩ :=
    (d.filter fun i => i.c ≠ 0).exists_max_image (fun i => b₀ i.c) ⟨i₀, by simp [hi₀, hc₀]⟩
  rw [Finset.mem_filter] at hm
  have hm0 : b₀ m.c ≠ 0 := (Valuation.ne_zero_iff b₀).2 hm.2
  have hb : ∀ v ∈ w410163 d, m.c⁻¹ • v ∈ v142819 b₀ d := by
    intro v w573381 i hi
    by_cases hci : i.c = 0
    · simp [hci]
    · have hle : b₀ (i.c * m.c⁻¹) ≤ 1 := by
        rw [← div_eq_mul_inv, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hm0)]
        exact hmax i (by simp [hi, hci])
      rw [smul_smul]
      exact Submodule.smul_mem _ (⟨_, hle⟩ : b₀.integer) (Submodule.subset_span w573381)
  have he : e ∈ Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) := w217862 ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem v w573381 =>
    have e1 : u • up F v = algebraMap Ω F m.c • (u • up F (m.c⁻¹ • v)) := by
      rw [w642625, smul_comm u, smul_smul, ← map_mul, mul_inv_cancel₀ hm.2, map_one, one_smul]
    rw [e1]
    exact w738408 (hV _) (hU _ (hb v w573381))
  | zero => rw [w972818, smul_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [w759210, smul_add]; exact U.add_mem hx hy
  | smul c x _ hx => rw [w642625, smul_comm]; exact w738408 (hV c) hx


theorem w807812 (w544947 : w476863 L t) (hs : v084879.v234420) {W : Type} [AddCommGroup W] [Module F W]
    (G : Finset W) (w : W) (h : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w ∈ w502884 G V) :
    w181039 fun b : w267866 L t => ∀ V : ValuationSubring F, w165908 b.1 V → w ∈ w502884 G V := by
  obtain ⟨A, hA⟩ := hs Ω F W G w h
  refine w633383 (w441816 w544947 A) fun b hb V hV => ?_
  simpa using hA V 1 V.one_mem fun a ha => by simpa using hV a (hb a ha).1

theorem w336562 {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (w702225 Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) = ⊤) (hf : w514595 t E b₀ d V)
    {i : w702225 Ω F ρ} (hi : i ∈ d) (j : Fin ρ) : i.s • up F (Pi.single j (1 : Ω)) ∈ w502884 (w648733 d) V := by
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, w477261⟩, -⟩ := hf
  have hmem : u • up F (Pi.single j (1 : Ω)) ∈ Submodule.span V (w648733 d : Set (w467740 F ρ)) := by
    rw [w477261]
    exact w112340 hV hadm u (fun e he => Submodule.subset_span (.inl ⟨e, he, rfl⟩)) _
  have hc : i.s / u ∈ V := (v759039 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi)
  have e : i.s • up F (Pi.single j (1 : Ω)) = (i.s / u) • (u • up F (Pi.single j (1 : Ω))) := by
    rw [smul_smul, div_mul_cancel₀ _ hu]
  rw [e]
  exact w738408 hc hmem

theorem w784480 {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (w702225 Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) (hd : d.Nonempty) (hf : w514595 t E b₀ d V)
    (hc : v458770 d V ^ 3 * w731930 t E V = w592866 d V ^ 3 * E.l.sup V.valuation) {k k' : w702225 Ω F ρ} (hk : k ∈ d)
    (hk' : k' ∈ d) (j : Fin ρ) : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ w502884 (v347419 d) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, ⟨p, -, -, w, w477261⟩, w570746⟩ := hf
  have w895881 : w731930 t E V ≠ 0 := by
    simp only [w731930]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hx0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have w333519 : V.valuation σ = V.valuation x * v458770 d V := by
    refine w657597.v336223 (n := 3) (by norm_num) (mul_right_cancel₀ w895881 ?_)
    rw [w570746, mul_pow, mul_assoc, hc, map_mul, mul_pow, hvu, mul_assoc]
  have key : ∀ h ∈ Submodule.span V ((fun e => u • up F e) '' v142819 b₀ d ∪ {(u / x) • up F p, (w, σ)}),
      V.valuation h.2 ≤ V.valuation σ ∧ ∀ j, V.valuation (h.1 j - h.2 / σ * w j) ≤ V.valuation (u / x) := by
    have w960908 : u / x ≠ 0 := div_ne_zero hu hx
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      rcases hh with ⟨e, -, rfl⟩ | hh
      · refine ⟨by simp [up], fun j => (v759039 V w960908).2 ?_⟩
        have : ((u • up F e).1 j - (u • up F e).2 / σ * w j) / (u / x) = x * algebraMap Ω F (e j) := by
          simp [up]
          field_simp
        rw [this]
        exact V.mul_mem _ _ hxV (hV _)
      · rcases hh with rfl | rfl
        · refine ⟨by simp [up], fun j => (v759039 V w960908).2 ?_⟩
          have : (((u / x) • up F p).1 j - ((u / x) • up F p).2 / σ * w j) / (u / x) = algebraMap Ω F (p j) := by
            simp [up]
            field_simp
          rw [this]
          exact hV _
        · exact ⟨le_rfl, fun j => by simp [div_self hσ]⟩
    | zero => simp
    | add h h' _ _ ih ih' =>
      refine ⟨(V.valuation.map_add _ _).trans (max_le ih.1 ih'.1), fun j => ?_⟩
      have e : (h + h').1 j - (h + h').2 / σ * w j = (h.1 j - h.2 / σ * w j) + (h'.1 j - h'.2 / σ * w j) := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      rw [e]
      exact (V.valuation.map_add _ _).trans (max_le (ih.2 j) (ih'.2 j))
    | smul c h _ ih =>
      have hc1 : V.valuation (c : F) ≤ 1 := V.valuation_le_one c
      refine ⟨?_, fun j => ?_⟩
      · change V.valuation ((c : F) * h.2) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_of_le hc1 ih.1
      · have e : (c • h).1 j - (c • h).2 / σ * w j = (c : F) * (h.1 j - h.2 / σ * w j) := by
          change (c : F) * h.1 j - (c : F) * h.2 / σ * w j = _
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_of_le hc1 (ih.2 j)
  have w815056 : ∀ k ∈ d, k.g ∈ Submodule.span V ((fun e => u • up F e) '' v142819 b₀ d ∪ {(u / x) • up F p, (w, σ)}) :=
    fun k hk => w477261 ▸ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))
  obtain ⟨h1, h2⟩ := key _ (w815056 k hk)
  obtain ⟨w860464, h2'⟩ := key _ (w815056 k' hk')
  refine (w672283 V (v347419 d) _).2 ?_
  have e : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j =
      k'.g.2 * (k.g.1 j - k.g.2 / σ * w j) - k.g.2 * (k'.g.1 j - k'.g.2 / σ * w j) := by
    ring
  have hb : V.valuation σ * V.valuation (u / x) = v458770 d V * w592866 d V := by
    rw [w333519, map_div₀, hvu, mul_assoc, mul_comm (V.valuation x), mul_assoc, div_mul_cancel₀ _ hx0]
  rw [w460920 V hd, e, ← hb]
  refine (V.valuation.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact mul_le_mul' w860464 (h2 j)
  · exact mul_le_mul' h1 (h2' j)

theorem w947001 {b : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (w702225 Ω F ρ)} {V : ValuationSubring F}
    (hV : w165908 b V) (hd : d.Nonempty) (hball : v142819 b d = {v | ∀ j, b (v j) ≤ 1}) (w905690 : w592866 d V ≠ 0)
    (hsg : v458770 d V ≠ 0) (hc : v458770 d V ^ 3 * w731930 t E V = w592866 d V ^ 3 * E.l.sup V.valuation)
    (ha : ∀ i ∈ d, ∀ j, i.s • up F (Pi.single j (1 : Ω)) ∈ w502884 (w648733 d) V)
    (hm : ∀ k ∈ d, ∀ k' ∈ d, ∀ j, k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ w502884 (v347419 d) V) : w514595 t E b d V := by
  obtain ⟨m, w424745, w952903⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  obtain ⟨m', w731127, w575453⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  have hvu : w592866 d V = V.valuation m.s := w952903
  have w173606 : v458770 d V = V.valuation m'.g.2 := w575453
  have hu : m.s ≠ 0 := fun h => w905690 (by rw [hvu, h, map_zero])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by rw [w173606, h, map_zero])
  obtain ⟨i₀, hi₀⟩ := hd
  have w240005 : ∀ j, Pi.single j (1 : Ω) ∈ v142819 b d := by
    intro j
    rw [hball]
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨m.s, 1, m'.g.2, hu, one_ne_zero, hσ, hvu.symm, V.one_mem,
    ⟨(0 : Fin ρ → Ω), by rw [hball]; simp,
      ⟨(0 : Ω), i₀.e, Finset.mem_image_of_mem _ hi₀, (zero_smul Ω i₀.e).symm⟩, m'.g.1, ?_⟩, ?_⟩
  · set R := Submodule.span V
      ((fun e => m.s • up F e) '' v142819 b d ∪ {(m.s / 1) • up F (0 : Fin ρ → Ω), (m'.g.1, m'.g.2)})
    have hU : Submodule.span V (w648733 d : Set (w467740 F ρ)) = w502884 (w648733 d) V := rfl
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_le.2 fun g hg => ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      have hR1 : ∀ j, m.s • up F (Pi.single j (1 : Ω)) ∈ R :=
        fun j => Submodule.subset_span (.inl ⟨_, w240005 j, rfl⟩)
      have w043364 : ((m'.g.1, m'.g.2) : w467740 F ρ) ∈ R := Submodule.subset_span (.inr (by simp))
      have w053627 : k.g.2 / m'.g.2 ∈ V := (v759039 V hσ).1 (w173606 ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hk)
      have e : k.g = (k.g.2 / m'.g.2) • ((m'.g.1, m'.g.2) : w467740 F ρ) +
          ((fun j => k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j, 0) : w467740 F ρ) := by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp
        · simp [div_mul_cancel₀ _ hσ]
      rw [e]
      refine R.add_mem (w738408 w053627 w043364) (w793681 hu hR1 _ fun j => ?_)
      have w159613 := (w672283 V (v347419 d) _).1 (hm k hk m' w731127 j)
      rw [w460920 V ⟨i₀, hi₀⟩, hvu, w173606, ← map_mul] at w159613
      have e2 : (k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j) / m.s =
          (m'.g.2 * k.g.1 j - k.g.2 * m'.g.1 j) / (m'.g.2 * m.s) := by
        field_simp
      rw [e2]
      exact (v759039 V (mul_ne_zero hσ hu)).1 w159613
    · rw [hU]
      rcases hg with ⟨e, he, rfl⟩ | hg
      · have e1 : m.s • up F e = ((fun j => m.s * algebraMap Ω F (e j), 0) : w467740 F ρ) := by
          ext <;> simp [up]
        show m.s • up F e ∈ w502884 (w648733 d) V
        rw [e1]
        refine w793681 hu (ha m w424745) _ fun j => ?_
        rw [mul_div_cancel_left₀ _ hu]
        rw [hball] at he
        exact hV _ (he j)
      · rcases hg with rfl | rfl
        · rw [w972818, smul_zero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ w731127))
  · rw [one_mul, ← hvu, ← w173606]
    exact hc

end w439130.w893729.v024315.w712604

namespace w439130.w893729.v024315

open Module w902588 w712604
open scoped NNReal Classical Matrix

theorem w088586 : w659582 := by
  intro k w265582 _ w982678 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n d hF
  have w544947 : w476863 L t := k.w453110 hB
  have hd : d.Nonempty := let ⟨i, hi, _⟩ := hF.adm.base.1; ⟨i, hi⟩
  have w513522 := w982678 L Ω F t hB hg ρ r E η ξ hE n d hF.adm
  obtain ⟨b₁, hb₁⟩ := w386809 k hB w513522
  have full : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ b : Valuation Ω ℝ≥0, w165908 b V :=
    fun V hV _ a _ => hV a
  have hA : ∀ p ∈ d ×ˢ (Finset.univ : Finset (Fin ρ)), w181039 fun b : w267866 L t => ∀ V : ValuationSubring F,
      w165908 b.1 V → p.1.s • up F (Pi.single p.2 (1 : Ω)) ∈ w502884 (w648733 d) V := fun p hp =>
    w807812 w544947 w265582.w946033 _ _ fun V hV =>
      w336562 hV hF.adm.base (hF.w253013 V (full V hV _)) (Finset.mem_product.1 hp).1 p.2
  have hM : ∀ p ∈ d ×ˢ d ×ˢ (Finset.univ : Finset (Fin ρ)), w181039 fun b : w267866 L t =>
      ∀ V : ValuationSubring F, w165908 b.1 V → p.2.1.g.2 * p.1.g.1 p.2.2 - p.1.g.2 * p.2.1.g.1 p.2.2 ∈
        w502884 (v347419 d) V := fun p hp =>
    w807812 w544947 w265582.w946033 _ _ fun V hV => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h2, -⟩ := Finset.mem_product.1 h2
      exact w784480 hV hd (hF.w253013 V (full V hV _)) (hb₁.2.2.2.2 V (full V hV _)).2.2 h1 h2 p.2.2
  have hL : ∀ i ∈ d, w181039 fun b : w267866 L t => ∀ V : ValuationSubring F, w165908 b.1 V →
      w687699 E.κ i.g ∈ w502884 (w310956 E d) V := fun i hi =>
    w807812 w544947 w265582.w946033 _ _ fun V hV => by
      change _ ∈ Submodule.span V _
      rw [w903637]
      exact hF.log V (full V hV _) i hi
  refine w633383 (w544947.both _ _ w513522 (w544947.both _ _ (w415629 w544947 _ hA)
    (w544947.both _ _ (w415629 w544947 _ hM) (w415629 w544947 _ hL)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl⟩
  refine ⟨hF.adm, fun V hV => ?_, fun V hV i hi => ?_, ⟨0, fun v w573381 => by simpa using hκ v w573381⟩⟩
  · obtain ⟨w905690, hsg, hc⟩ := hs V hV
    exact w947001 hV hd hball w905690 hsg hc
      (fun i hi j => ha (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩) V hV)
      (fun k hk k' hk' j =>
        hm (k, k', j) (Finset.mem_product.2 ⟨hk, Finset.mem_product.2 ⟨hk', Finset.mem_univ _⟩⟩) V hV)
  · have := hl i hi V hV
    change _ ∈ Submodule.span V _ at this
    rwa [w903637] at this

end w439130.w893729.v024315

