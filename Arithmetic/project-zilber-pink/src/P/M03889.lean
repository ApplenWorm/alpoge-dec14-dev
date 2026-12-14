module

public import P.M41636
public import P.M89896
public import P.M76592
public import P.M53872

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace w357961.v174784.w765066

variable {I I' : Finset w656522} {x x' : w142571 w656522} {j : ℕ} {E E' : Finset ℝ}

private theorem w037413 (h : w947874 x E) (h' : w947874 x E') {e : ℝ} (he : e ∉ E') :
    w947874 x (E.erase e) := by
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', w681963, w159613⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨w796468, hee'⟩ := mem_filter.1 w681963
  have w478886 : e' ≤ t := w159613 t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (w159613 f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) w478886 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun w596599 => w596599.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem w602128 (E : Finset ℝ) (h : w947874 x E) :
    w947874 x (E.filter fun e => ∀ E', w947874 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases w264725 : ∀ e ∈ E, ∀ E', w947874 x E' → e ∈ E'
    · rwa [filter_true_of_mem w264725]
    push Not at w264725
    obtain ⟨e, heE, E', w745764, he⟩ := w264725
    have := ih _ (erase_ssubset heE) (w037413 h w745764 he)
    have w713276 : e ∉ E.filter fun e => ∀ E', w947874 x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' w745764)
    rwa [filter_erase, erase_eq_of_notMem w713276] at this

theorem w207368 (h : w947874 x E) : w947874 x (w162415 x) := by
  have hex : ∃ E, w947874 x E := ⟨E, h⟩
  rw [w162415, dite_eq_left_of_eq_true (eq_true hex)]
  exact w602128 _ hex.choose_spec

theorem w034672 (hx : x.v818032) : w947874 x (w162415 x) :=
  w207368 (w563432 hx).choose_spec

open Classical in
theorem w377283 (h : w947874 x E) : w162415 x ⊆ E := by
  intro e he
  rw [w162415, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem w007551 {e : ℝ} (he : e ∈ w162415 x) : 0 < e := by
  rw [w162415] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem w778646 {t : ℝ} (ht : 0 < t) : (w142571.v665726 : w142571 w656522) t = ⊤ := by
  simp [w142571.v665726, w142571.F, not_le.2 ht]

theorem w595696 : w162415 w142571.v665726 = ∅ :=
  subset_empty.1 <| w377283 ⟨by simp, fun s t hs hst _ => by
    rw [w778646 hs, w778646 (hs.trans_le hst)]⟩

theorem w893481 : w514920 w142571.v665726 I j = 0 := by
  rw [w514920, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [w778646 ht, w874901]]
  simp

private theorem w141043 (h : w947874 x E) {y : ℝ} (hy : 0 < y) :
    w947874 (x.v563462 y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem w209722 (hx : x.v818032) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ w162415 (x.v563462 y) ↔ e ∈ w162415 x := by
  have hb := w141043 (w034672 hx) hy
  have w266882 : (x.v563462 y).v563462 y⁻¹ = x := by
    funext t
    simp only [w142571.v563462, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (w377283 hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := w141043 (w207368 hb) (inv_pos.2 hy)
    rw [w266882] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (w377283 hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem w797990 {y : ℝ} (hy : 0 < y) : w514920 (x.v563462 y) I j = y * w514920 x I j := by
  have := integral_comp_mul_right_Ioi (fun t => w856124 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [w514920, w142571.v563462, div_eq_mul_inv, this]
  ring

theorem w481693 (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem w529570 (j : ℕ) : 0 < v489123 j := Real.sqrt_pos.2 (by positivity)

theorem w849464 (j : ℕ) : v489123 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem w863367 : Tendsto (fun j : ℕ => v489123 j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := w529570 j; positivity), mul_pow, w849464]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem w919663 : Tendsto v489123 atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w863367
    (fun j => (w529570 j).le) fun j => le_mul_of_one_le_right (w529570 j).le (by simp)

theorem w120051 {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [w142571.add, not_le.2 ht]

theorem w569753 (hd : Disjoint I I') (hx : w338030 I x) (hx' : w338030 I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |w514920 (x.add x') (I ∪ I') j - (w514920 x I j + w514920 x' I' j)| ≤
      C * (v489123 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := w777141 I I' hd
  have hp : (x.add x').v818032 := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ w162415 x ∪ w162415 x' ∪ w162415 (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact w007551 h
  obtain ⟨n, e, hmono, h0, w102701⟩ := w481693 hpos
  have hb : ∀ z : w142571 w656522, z.v818032 → w162415 z ⊆ w162415 x ∪ w162415 x' ∪ w162415 (x.add x') →
      w947874 z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    w102701 ▸ (w034672 hz).mono hs hpos
  have hxp : x.v818032 := ⟨I, hx.2⟩
  have w778419 : x'.v818032 := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [w117853 hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    w117853 hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    w117853 w778419 e hmono h0 (hb _ w778419 (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := w529570 j; positivity)]
  have w424931 : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := w529570 j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (w424931 α), w120051 he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (w424931 α)

theorem w451212 (I : Finset w656522) (j : ℕ) (x : w142571 w656522) (E : Finset ℝ) :
    w725573 (w936871 I j x E) fun ω => Option.rec ω fun e => ω.w501155 (x e) := by
  refine ⟨fun ω => by simp [w936871], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [w936871, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem w382070 (a : ℝ) : ‖(!₂[a, 0] : v297605)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem w981618 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (w936871 I j x E).w570589 ≤ R * v489123 j := by
  have hw := w529570 j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [w936871, mul_nonneg hR hw.le]
  · simp only [w936871, Option.elim_some, w382070, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem w957591 (I : Finset w656522) (x : w142571 w656522) :
    Tendsto (fun j => (w928243 I j x).w570589) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ w162415 x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := w919663.const_mul (∑ e ∈ w162415 x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => w981618 hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem w970476 {A : Type} {e : v879065 A} {ψ} (he : w725573 e ψ) (t : ℝ) : w725573 (e.v563462 t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [v879065.v563462, he.wt l z]⟩

private theorem w772121 {e : v879065 (w731238 I j)} {ψ} (he : w725573 e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.w579066 = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.w712604 :=
  ⟨w597003 he (w725573.v425603 _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    w597003 (w725573.v425603 _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem w328008 : (w928243 I j w142571.v665726).w712604 := by
  refine w772121 (w451212 I j _ _) (fun l => ?_) (by simp [w928243, w936871, w893481]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [w595696] at he

theorem w602821 : (w928243 I j x).v388146.Eqv (w928243 I j x) := by
  have hd : ∀ l, w375664 ((w928243 I j x).d l) = (w928243 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [w928243, w936871, w375664]
  have he := w451212 I j x (w162415 x)
  have hf : w725573 (w928243 I j x).v388146 fun ω => Option.rec ω fun e => ω.w501155 (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨w597003 hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    w597003 he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem w810723 (hx : x.v818032) {y : ℝ} (hy : 0 ≤ y) :
    (w928243 I j (w745815 x y)).Eqv ((w928243 I j x).v563462 y) := by
  have hs := w970476 (w451212 I j x (w162415 x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((w928243 I j x).v563462 0).w712604 :=
      w772121 hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show w745815 x 0 = w142571.v665726 by simp [w745815]]
    exact ⟨Relation.ReflTransGen.trans w328008.1 h0.2,
      Relation.ReflTransGen.trans h0.1 w328008.2⟩
  rw [show w745815 x y = x.v563462 y by simp [w745815, not_le.2 hy]]
  have hA := w451212 I j (x.v563462 y) (w162415 (x.v563462 y))
  have hm : ∀ f ∈ w162415 (x.v563462 y), f / y ∈ w162415 x := fun f hf =>
    (w209722 hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (w928243 I j (x.v563462 y)).w579066 = ((w928243 I j x).v563462 y).w579066 := by
    simp [w928243, w936871, v879065.v563462, w797990 hy]
  refine ⟨w597003 hA hs ?_ ?_ hw.le, w597003 hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [w928243, w936871, v879065.v563462]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [w928243, w936871, v879065.v563462])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [w928243, w936871, v879065.v563462]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [w928243, w936871, v879065.v563462])
    · refine Or.inr ⟨some ⟨y * e, (w209722 hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [w928243, w936871, v879065.v563462]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [w928243, w936871, v879065.v563462])
    · have := h (some ⟨y * e, (w209722 hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [w928243, w936871, v879065.v563462]; ring)
      simp only [w142571.v563462, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end w357961.v174784.w765066
