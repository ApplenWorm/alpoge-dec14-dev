module
public import P.M14356
public import P.M43692
public import P.M11702
public import P.M77904

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w268495.w893547
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section w923560

variable {E : w541013 L}

theorem w810841 (sc : w816080) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
  linarith [(sc.w694196 P hP).2]

theorem w870947 (E : w541013 L) : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)

theorem w100852 (E : w541013 L) : (5 : ℝ) ≤ E.Z := by
  have hc : Fintype.card E.w.D = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hd : 1 ≤ Fintype.card E.w.D := by
    rw [hc]
    exact Nat.card_pos
  have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.w982104
  calc (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := h5
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ (by linarith) (by omega)
    _ ≤ E.Z := E.pow_le

theorem w793552 (E : w541013 L) : Real.exp (E.Z ^ 2) ≤ (E.top : ℝ) := by
  have w512847 := w100852 E
  have hP : (3 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.w982104
    exact_mod_cast (by omega : 3 ≤ (E.p.1.P : ℕ))
  have w429335 : E.Z ^ 2 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) (Nat.le_ceil _)
  calc Real.exp (E.Z ^ 2) ≤ Real.exp (⌈E.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 w429335
    _ = Real.exp 1 ^ ⌈E.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (E.top : ℝ) := by
        simp only [w541013.top, Nat.cast_pow]

theorem w547118 (F : E.w958371) : F.q * E.Υ ≤ E.top := by
  have h : ((F.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
    push_cast
    exact F.w213170.trans (w793552 E)
  exact_mod_cast h

theorem w429034 (E : w541013 L) {m r q : ℕ} (h : E.v886155 m r q) : E.v886155 m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have w053036 : 1 ≤ E.Υ := w870947 E
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q w053036) h3
    · exact h3.le
  exact ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

theorem w149155 (F : E.w958371) : E.v886155 F.m (2 * F.r) F.q := by
  obtain ⟨h1, h2, h3⟩ := F.side
  have w053036 : 1 ≤ E.Υ := w870947 E
  have w787792 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast w053036
  have hY : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (zero_le_one.trans (w810841 E.sc)) _
  refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w787792 (by norm_num)) hY
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w053036 (by norm_num))

theorem w521807 (F : E.w958371) : E.v886155 F.m (2 * F.r) F.q₁ := by
  obtain ⟨h1, h2, -⟩ := F.side
  have w053036 : 1 ≤ E.Υ := w870947 E
  have w280692 : 0 < E.Υ := w053036
  have w181936 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hqt := w547118 F
  refine ⟨?_, ?_, Or.inl (w181936.trans ((Nat.le_mul_of_pos_right _ w053036).trans hqt))⟩
  · have hy : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (w810841 E.sc)
    rcases Nat.eq_or_lt_of_le w053036 with h | h
    · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← h, Nat.div_one]
      have w860464 : (E.Υ : ℝ) = 1 := by exact_mod_cast h.symm
      rw [hq, w860464]
      rw [w860464] at h1
      simpa using h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h
      have hdm := Nat.div_add_mod F.q E.Υ
      have hml := Nat.mod_lt F.q w280692
      have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        rw [F.q₁_eq]
        have : F.q < (F.q / E.Υ + 1) * E.Υ := by
          rw [add_mul, one_mul, mul_comm]
          omega
        exact_mod_cast this
      set y := E.sc.Y ^ F.m
      set u := (E.Υ : ℝ)
      have h3 : y * u ^ 3 < F.q₁ + 1 := by
        have hmul : y * u ^ 3 * u < ((F.q₁ : ℝ) + 1) * u := by
          calc y * u ^ 3 * u = y * u ^ 4 := by ring
            _ ≤ (F.q : ℝ) := h1
            _ < _ := hlt
        exact lt_of_mul_lt_mul_right hmul (by linarith)
      have hu2 : 4 ≤ u ^ 2 := by nlinarith
      have w003997 : 1 ≤ y * u ^ 2 := by nlinarith
      have w424931 : y * u ^ 2 + 1 ≤ y * u ^ 3 := by
        have : y * u ^ 3 = y * u ^ 2 * u := by ring
        rw [this]
        nlinarith
      linarith
  · rw [F.q₁_eq, Nat.le_div_iff_mul_le w280692]
    calc E.P ^ (2 * F.r) * E.Υ ^ 2 * E.Υ = E.P ^ (2 * F.r) * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w053036 (by norm_num))
      _ ≤ F.q := h2

end w923560

section w566519

variable {E : w541013 L}

theorem w451006 (F : E.w958371) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.w132638
  have hq : 0 < (E.w646443 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.w431157; omega) hm
  show F.i < F.i + (E.w646443 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.w646443 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem w183203 (F : E.w958371) : w354910.w662836 E.g F.m F.w456816 := by
  unfold w958371.w456816
  refine w777362.w528179.w958108 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [w541013.w807316]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.w364546 k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [w541013.w807316]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.w208730 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [w541013.w807316]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem w355349 (F : E.w958371) : w354910.w662836 E.g F.m F.c := by
  unfold w958371.c
  refine w777362.w528179.w958108 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact w777362.w528179.w282824 E F.r (fun _ _ k => F.w364546 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact w777362.w528179.w221432 E F.r (fun _ _ => F.w208730) τ j k
  · split_ifs
    · rfl
    · exact w777362.w528179.w153292 E _ (F.r_le.trans hk) τ j

theorem w924911 (F : E.w958371) : w354910.w662836 E.g F.m F.v116123 := by
  unfold w958371.v116123
  refine w777362.w528179.w958108 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · exact w777362.w528179.w282824 E F.r (fun _ _ k => F.w364546 k) τ j k
  · exact w777362.w528179.w221432 E F.r (fun _ _ => F.w208730) τ j k
  · exact w777362.w528179.w153292 E _ (F.r_le.trans hk) τ j

theorem w165576 (F : E.w958371) : w354910.w662836 E.g F.m F.y := by
  refine w481474.w680212 E (fun τ j => ?_)
  simp only [w637528]
  split_ifs
  · exact F.w079639.trans F.r_le
  · exact Nat.zero_le _

theorem w993398 (F : E.w958371) : w354910.w662836 E.g F.m F.s := by
  refine w481474.w680212 E (fun τ j => ?_)
  have hV := w451006 F
  have hf := F.w079639
  have hr := F.r_le
  simp only [Pi.add_apply, w637528]
  split_ifs with h1 h2 <;> omega

end w566519

theorem w123737 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (∀ a ∈ [F.y, F.s, F.w456816, F.v116123, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.w323743 F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.v886155 F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top := by
  obtain ⟨c₁, h₁⟩ := w621177.w141112 (L := L)
  refine ⟨c₁, fun E hE F => ?_⟩
  have w053036 := w870947 E
  have hqt : F.q * E.Υ ≤ E.top := w547118 F
  have w181936 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have w567273 : F.q₁ * E.Υ ≤ E.top := w181936.trans ((Nat.le_mul_of_pos_right _ w053036).trans hqt)
  have w154661 : F.q₁ ≤ E.top := (Nat.le_mul_of_pos_right _ w053036).trans w567273
  have sq := w149155 F
  have sq₁ := w521807 F
  have st := w429034 E sq
  have w604799 : ∀ a, w354910.w662836 E.g F.m a → E.w323743 F.m a F.q := fun a ha =>
    ⟨F.w562341, F.m_le_n, F.w032480, ha, F.adm⟩
  have hon : ∀ a ∈ [F.y, F.s, F.w456816, F.v116123, F.c], w354910.w662836 E.g F.m a := by
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact w165576 F
    · exact w993398 F
    · exact w183203 F
    · exact w924911 F
    · exact w355349 F
  refine ⟨fun a ha q hq => ?_, fun q hq => ?_, hqt, w567273⟩
  · have h0 := w604799 a (hon a ha)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h0
    · exact h₁ E hE F.m (2 * F.r) F.q F.q₁ a h0 sq₁ w154661
    · exact h₁ E hE F.m (2 * F.r) F.q E.top a h0 st le_rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact sq
    · exact sq₁
    · exact st

theorem w436784 {E : w541013 L} {m : ℕ} {a : w354910 L} (h : w354910.w662836 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    w354910.w662836 E.g m (t • a) := by
  intro τ
  obtain ⟨h1, h2, h3⟩ := h τ
  refine ⟨?_, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩, fun k μ => ?_⟩
  · unfold w849085 at h1 ⊢
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h1
    refine ⟨fun k => ?_, ⟨B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply]
      exact (hm k).const_smul t
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left bot_le ht).trans (hB k μ)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd k μ) bot_le
    · simp only [Pi.smul_apply, hz k hk, _root_.smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, h2.1 k i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul, h2.2 k μ hμ, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_one' ht (h3 k μ)

end w920300.w541013.w268495.w893547

end
