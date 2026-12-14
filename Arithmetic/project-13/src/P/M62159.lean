module

public import P.M84332
import P.M42158
import P.M23878

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def v066965 (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def w485201 (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def w109547 (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def w668408 (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def v929462 (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def w637976 (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.v929462 n C₀)
end Sc
def v620471 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.w668408 C}

theorem Sc.w668408.mono {C C' : ℕ} {s : Sc} (h : s.w668408 C) (hC : C' ≤ C) : s.w668408 C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem w412563 {p : Sc → Prop} : (∀ᶠ s in v620471, p s) ↔ ∃ C, ∀ s : Sc, s.w668408 C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.w668408 C} := fun _ _ hC _ hs => Sc.w668408.mono hs hC
  simpa [v620471] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem w375901 (C : ℕ) : ∀ᶠ s : Sc in v620471, s.w668408 C := w412563.2 ⟨C, fun _ h => h⟩
theorem w028810 (c : ℝ) : ∀ᶠ s : Sc in v620471, c ≤ s.t :=
  (w375901 ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem w861565 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.t ^ a ≤ s.lam := by
  filter_upwards [w028810 c, w028810 0, w375901 (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem w194841 (c : ℝ) : ∀ᶠ s : Sc in v620471, c ≤ s.lam := by simpa using w861565 c 0
theorem w687751 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.lam ^ a ≤ s.J := by
  filter_upwards [w194841 c, w194841 0, w375901 (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem w163605 (c : ℝ) : ∀ᶠ s : Sc in v620471, c ≤ s.J := by simpa using w687751 c 0
theorem w580555 : ∀ᶠ s : Sc in v620471, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [w028810 2, w375901 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem w107971 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem w739528 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.t ^ b * s.w485201 (a + b + 1) ≤ s.w485201 a := by
  filter_upwards [w028810 c, w028810 1] with s hc h1
  exact w107971 (one_pos.trans_le h1) hc b a
theorem w665127 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.lam ^ b * s.w109547 (a + b + 1) ≤ s.w109547 a := by
  filter_upwards [w194841 c, w194841 1] with s hc h1
  exact w107971 (one_pos.trans_le h1) hc b a
theorem w639933 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.w109547 1 ≤ s.w485201 a := by
  filter_upwards [w861565 c a, w028810 1, w194841 1] with s hc ht hl
  have w630299 : 0 < s.t ^ a := by positivity
  rw [Sc.w109547, Sc.w485201, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) w630299, one_mul]
  exact hc
theorem w825825 (a : ℕ) : ∀ᶠ s : Sc in v620471, 1 ≤ s.w485201 a * s.lam := by
  filter_upwards [w861565 1 a, w028810 1] with s hc ht
  rw [Sc.w485201, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem w705811 : ∀ᶠ s : Sc in v620471, (∀ a, 0 < s.w485201 a) ∧ Antitone s.w485201 ∧ (∀ a, 0 < s.w109547 a) ∧ Antitone s.w109547 := by
  filter_upwards [w028810 1, w194841 1] with s ht hl
  refine ⟨fun a => by unfold Sc.w485201; positivity, fun a b hab => ?_, fun a => by unfold Sc.w109547; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem w537993 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, 20 * s.t ≤ s.w637976 n C₀ ∧
    s.w637976 n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.v929462 n C₀ := by
  filter_upwards [w163605 2, w163605 (2 ^ (n + 3)), w028810 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have w513829 : 0 < s.J := by linarith
  have w368594 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have w800715 : s.J ^ N ≤ s.v929462 n C₀ := Nat.le_ceil _
  have w974735 : (s.v929462 n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.v929462 n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ w800715⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.w637976 n C₀ := Real.log_le_log (by positivity) w800715
  · calc s.w637976 n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) w974735
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem w138294 {p : Sc → Prop} (h : ∀ᶠ s in v620471, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := w412563.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have w740289 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J w513829 h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans w513829
  filter_upwards [w740289, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J w513829 w413845 h2 l hl hl'
  have w462571 : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨w413845, w462571, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) w462571) hl' C
    _ ≤ J := by rwa [← pow_mul]

def w353565 (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem w353565.v359705 (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : w353565 C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem w353565.w635013 {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : w353565 C₀ J, p.1.1 = q := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, Nat.ceil_le.1 h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨Nat.ceil_le.2 p.2.1, Nat.le_floor p.2.2⟩, p.1.2⟩
theorem w353565.v327114 (C₀ : ℕ) (J : ℝ) : Finite (w353565 C₀ J) :=
  Finite.of_injective (β := ↥((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime))
    (fun p => ⟨p.1.1, w353565.w635013.2 ⟨p, rfl⟩⟩) fun _ _ h => w353565.v359705 C₀ J (Subtype.mk.inj h)
instance (C₀ : ℕ) (J : ℝ) : Finite (w353565 C₀ J) := w353565.v327114 C₀ J
def w716020 (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem w353565.v728609 {C₀ : ℕ} {J : ℝ} (T : Finset (w353565 C₀ J)) : T.card ≤ w716020 C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => Finset.mem_coe.2 (w353565.w635013.2 ⟨p, rfl⟩))
    (w353565.v359705 C₀ J).injOn
def w953472 {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : w353565 C₀ J → Prop) : Prop :=
  ∃ w757149 : Finset ℕ, (w757149.card : ℝ) ≤ ε * w716020 C₀ J ∧ ∀ p : w353565 C₀ J, p.1.1 ∉ w757149 → Q p
namespace w953472
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : w353565 C₀ J → Prop}
theorem v586705 (hε : 0 ≤ ε) (h : ∀ p, Q p) : w953472 ε Q := ⟨∅, by simpa using by positivity, fun p _ => h p⟩
theorem mono (h : w953472 ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : w953472 ε' Q' :=
  let ⟨b, hb, H⟩ := h
  ⟨b, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (H p hp)⟩
theorem w370394 (T : Finset (w353565 C₀ J)) (hT : (T.card : ℝ) ≤ ε * w716020 C₀ J) (h : ∀ p ∉ T, Q p) : w953472 ε Q :=
  ⟨T.image fun p => p.1.1, le_trans (by exact_mod_cast Finset.card_image_le) hT,
    fun p hp => h p fun hpT => hp (Finset.mem_image_of_mem _ hpT)⟩
theorem v873474 (h : w953472 ε Q) (h' : w953472 ε' Q') : w953472 (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨b', hb', H'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · have : ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le b b'
    linarith
  · rw [Finset.mem_union, not_or] at hp
    exact ⟨H p hp.1, H' p hp.2⟩
theorem w104199 {N : ℕ} {Q : Fin N → w353565 C₀ J → Prop} (h : ∀ i, w953472 ε (Q i)) :
    w953472 (N * ε) fun p => ∀ i, Q i p := by
  choose b hb H using h
  refine ⟨Finset.univ.biUnion b, ?_, fun p hp i => H i p fun hi => hp (Finset.mem_biUnion.2 ⟨i, by simp, hi⟩)⟩
  calc ((Finset.univ.biUnion b).card : ℝ) ≤ ∑ i, ((b i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * w716020 C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * w716020 C₀ J := by simp [mul_assoc]
theorem w284972 (h : w953472 ε Q) (hε : ε < 1) (hn : 0 < w716020 C₀ J) : ∃ p, Q p := by
  obtain ⟨b, hb, H⟩ := h
  have hn' : (0 : ℝ) < w716020 C₀ J := by exact_mod_cast hn
  have hlt : b.card < w716020 C₀ J := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn' hε)
  obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, rfl⟩ := w353565.w635013.1 hq
  exact ⟨p, H p hqb⟩
theorem w215697 (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B) (hB : 2 * B ≤ ε * δ * w716020 C₀ J) :
    w953472 (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (w353565 C₀ J)
  have hB0 : 0 ≤ B := by simpa using h ∅
  have hM : 0 ≤ ε * w716020 C₀ J := nonneg_of_mul_nonneg_right (a := δ) (by linarith) hδ
  have w463900 : ∀ p : Nat.Primes, 1 ≤ 2 * Real.log (p : ℕ) := fun p => by
    have : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hsum : ∑ p : w353565 C₀ J, f p.1 ≤ δ * (ε * w716020 C₀ J) :=
    calc ∑ p : w353565 C₀ J, f p.1 ≤ ∑ p : w353565 C₀ J, 2 * (f p.1 * Real.log (p.1 : ℕ)) :=
          Finset.sum_le_sum fun p _ => by nlinarith [h0 p.1, w463900 p.1]
      _ = 2 * ∑ q ∈ Finset.univ.image fun p : w353565 C₀ J => p.1, f q * Real.log (q : ℕ) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
            fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ 2 * B := by gcongr; exact h _
      _ ≤ δ * (ε * w716020 C₀ J) := by linarith
  exact w370394 _ (w816080.w013898 _ _ (fun p _ => h0 p.1) hδ.le hM hsum) fun p hp => by simpa using hp
theorem w162647 {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * w716020 C₀ J) :
    w953472 (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m := by
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine ⟨m.natAbs.primeFactors, (w816080.w267459 hm').trans ?_, fun p hp hd => hp ?_⟩
  · rwa [Nat.cast_natAbs, Int.cast_abs]
  · exact Nat.mem_primeFactors.2 ⟨p.1.2, Int.natCast_dvd.1 hd, hm'⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → w353565 C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε)
    (hB : w953472 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ w953472 (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (w353565 C₀ J)
  set good : Finset (w353565 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  have w850081 : (𝔼 θ, ∑ p ∈ good, f θ p) ≤ B * good.card := by
    rw [Finset.expect_sum_comm, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, hθ₀, hθ⟩ := w816080.w869970 f₀ (fun θ => ∑ p ∈ good, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ w850081
  refine ⟨θ, hθ₀, ?_⟩
  have hcard : ((good.filter fun p => 3 * B / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    rcases good.eq_empty_or_nonempty with hg | ⟨p, hp⟩
    · simp [hg]
    have hB0 : 0 ≤ B := (Finset.expect_nonneg fun θ _ => h θ p).trans (Finset.mem_filter.1 hp).2
    refine w816080.w013898 _ _ (fun p _ => h θ p) (by positivity) (by positivity) (hθ.trans_eq ?_)
    field_simp
  have w183299 : w953472 ε fun p => p ∈ good → f θ p ≤ 3 * B / ε := by
    refine w370394 _ (hcard.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact w353565.v728609 good
  exact (w183299.v873474 hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
end w953472
theorem w082124 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, s.J ^ 9 ≤ w716020 C₀ s.J := by
  filter_upwards [w163605 (361 ^ 2)] with s w513829
  have h1 : 1 ≤ s.J := le_trans (by norm_num) w513829
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : w816080.w440245 m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨w094685, w423175⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast w094685)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast w423175
    linarith
  have w103511 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (w816080.w104838 w513829 w103511).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem w759494 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, 0 < w716020 C₀ s.J := by
  filter_upwards [w082124 h, w163605 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end w357961.w080701
