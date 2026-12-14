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
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu w713276 => H u (mem_erase.2 ⟨w713276, hu⟩)
  by_cases w660186 : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ w660186 else hE u hu hu'
  obtain ⟨w671154, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using w660186
  obtain ⟨e', w681963, w159613⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 w681963).2
  have w478886 : e' ≤ t := w159613 t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs w671154 fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le w671154) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => w159613 u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (w671154.trans hee'.le)) w478886 fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (w671154.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem w602128 (E : Finset ℝ) (h : w947874 x E) :
    w947874 x (E.filter fun e => ∀ E', w947874 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases w264725 : ∀ e ∈ E, ∀ E', w947874 x E' → e ∈ E'
    · rwa [filter_true_of_mem w264725]
    push Not at w264725
    obtain ⟨e, heE, E', w745764, he⟩ := w264725
    have := ih (E.erase e) (erase_ssubset heE) (w037413 h w745764 he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' w745764)

theorem w207368 (h : w947874 x E) : w947874 x (w162415 x) := by
  have h' : ∃ E, w947874 x E := ⟨E, h⟩
  rw [w162415, dite_eq_left h']
  exact w602128 _ h'.choose_spec

theorem w034672 (hx : x.v818032) : w947874 x (w162415 x) := w207368 (w563432 hx).choose_spec

theorem w377283 (h : w947874 x E) : w162415 x ⊆ E := by
  classical
  intro e he
  rw [w162415, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem w007551 {e : ℝ} (he : e ∈ w162415 x) : 0 < e := by
  by_cases h : ∃ E, w947874 x E
  · exact (w207368 h.choose_spec).1 e he
  · simp [w162415, dite_eq_right h] at he

theorem w778646 {t : ℝ} (ht : 0 < t) : (w142571.v665726 : w142571 w656522) t = ⊤ := by
  simp [w142571.v665726, w142571.F, ht.not_ge]

theorem w595696 : w162415 w142571.v665726 = ∅ :=
  subset_empty.1 (w377283 ⟨by simp, fun _ _ hs hst _ => by rw [w778646 hs, w778646 (hs.trans_le hst)]⟩)

theorem w893481 : w514920 w142571.v665726 I j = 0 := by
  rw [w514920, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [w778646 ht, w874901]]
  simp

private theorem w141043 (h : w947874 x E) {y : ℝ} (hy : 0 < y) :
    w947874 (x.v563462 y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem w209722 (hx : x.v818032) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ w162415 (x.v563462 y) ↔ e ∈ w162415 x := by
  have h₁ := w141043 (w034672 hx) hy
  have h₂ := w141043 (w207368 h₁) (inv_pos.2 hy)
  have hx' : (x.v563462 y).v563462 y⁻¹ = x := funext fun t => by
    rw [w142571.v563462, w142571.v563462, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', w681963, h'⟩ := mem_image.1 (w377283 h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ w681963
  · obtain ⟨e', w681963, rfl⟩ := mem_image.1 (w377283 h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem w797990 {y : ℝ} (hy : 0 < y) : w514920 (x.v563462 y) I j = y * w514920 x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => w856124 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [w514920, w142571.v563462, div_eq_mul_inv _ y, h]
  ring

theorem w481693 (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem w529570 (j : ℕ) : 0 < v489123 j := by unfold v489123; positivity

theorem w849464 (j : ℕ) : v489123 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem w863367 : Tendsto (fun j : ℕ => v489123 j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := w529570 j; positivity),
    ← sq, mul_pow, w849464]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem w919663 : Tendsto v489123 atTop (𝓝 0) :=
  squeeze_zero (fun j => (w529570 j).le)
    (fun j => le_mul_of_one_le_right (w529570 j).le (le_add_of_nonneg_left j.cast_nonneg)) w863367

theorem w120051 {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem w569753 (hd : Disjoint I I') (hx : w338030 I x) (hx' : w338030 I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |w514920 (x.add x') (I ∪ I') j - (w514920 x I j + w514920 x' I' j)| ≤ C * (v489123 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := w777141 I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ w162415 x ∪ w162415 x' ∪ w162415 (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact w007551 he
  obtain ⟨n, e, he, h0, w748464⟩ := w481693 hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [w117853 hp e he h0 (w748464 ▸ (w034672 hp).mono subset_union_right hE),
    w117853 hx.1.1 e he h0 (w748464 ▸ (w034672 hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    w117853 hx'.1.1 e he h0
      (w748464 ▸ (w034672 hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (w529570 j))]
  calc _ ≤ v489123 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (w529570 j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have w424931 : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg w424931, w120051 hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) w424931
    _ = _ := by rw [← sum_mul]; ring

theorem w451212 (I : Finset w656522) (j : ℕ) (x : w142571 w656522) (E : Finset ℝ) :
    w725573 (w936871 I j x E) fun ω => Option.rec ω fun e => ω.w501155 (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem w382070 (a : ℝ) : ‖(!₂[a, 0] : v297605)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem w981618 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (w936871 I j x E).w570589 ≤ R * v489123 j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (w529570 j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (w529570 j).le)
  · refine (w382070 _).trans_le ?_
    rw [abs_mul, abs_of_pos (w529570 j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (w529570 j).le

theorem w957591 (I : Finset w656522) (x : w142571 w656522) :
    Tendsto (fun j => (w928243 I j x).w570589) atTop (𝓝 0) := by
  have h := w919663.const_mul (∑ e ∈ w162415 x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => v879065.w806102 _) (fun j => w981618 (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem w772121 {e : v879065 (w731238 I j)} {ψ} (he : w725573 e ψ) (hd : ∀ l, e.d l = 0) (hw : e.w579066 = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.w712604 :=
  ⟨w597003 he (w725573.v425603 _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    w597003 (w725573.v425603 _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem w328008 : (w928243 I j w142571.v665726).w712604 := by
  refine w772121 (w451212 _ _ _ _) ?_ (neg_eq_zero.2 w893481) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [w595696] at he

theorem w602821 : (w928243 I j x).v388146.Eqv (w928243 I j x) := by
  have hd : ∀ l, (w928243 I j x).v388146.d l = (w928243 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [v879065.v388146, w928243, w936871, w375664]
  exact ⟨w597003 (w451212 _ _ _ _).v388146 (w451212 _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    w597003 (w451212 _ _ _ _) (w451212 _ _ _ _).v388146 (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem w810723 (hx : x.v818032) {y : ℝ} (hy : 0 ≤ y) : (w928243 I j (w745815 x y)).Eqv ((w928243 I j x).v563462 y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((w928243 I j x).v563462 0).w712604 :=
      w772121 ((w451212 _ _ _ _).v563462 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [w745815, ite_eq_left le_rfl]
    exact ⟨w328008.1.trans h.2, h.1.trans w328008.2⟩
  rw [w745815, ite_eq_right hy.not_ge]
  have hw : (w928243 I j (x.v563462 y)).w579066 = ((w928243 I j x).v563462 y).w579066 :=
    (congrArg Neg.neg (w797990 hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : w162415 x) (e' : w162415 (x.v563462 y)), y * e = e' →
      ((w928243 I j x).v563462 y).d (some e) = (w928243 I j (x.v563462 y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [v879065.v563462, w928243, w936871, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.v563462 y e' = x e := fun e e' h => by
    rw [← h, w142571.v563462, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((w928243 I j x).v563462 y).d none = 0 := smul_zero y
  have down : ∀ e' : w162415 (x.v563462 y), ∃ e : w162415 x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (w209722 hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨w597003 (w451212 _ _ _ _) ((w451212 _ _ _ _).v563462 y) ?_ ?_ hw.le,
    w597003 ((w451212 _ _ _ _).v563462 y) (w451212 _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.w501155 (x.v563462 y e') = ω'.w501155 (x.v563462 y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (w209722 hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.w501155 (x e) = ω'.w501155 (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (w209722 hx hy).2 e.2⟩) (hd _ _ rfl).symm

end w357961.v174784.w765066
