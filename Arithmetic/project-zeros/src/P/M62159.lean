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
  obtain ⟨h1, h2, h3⟩ := h
  have hC' : (C' : ℝ) ≤ C := by exact_mod_cast hC
  have hl : 1 ≤ s.lam := by
    refine le_trans ?_ h2
    rcases C.eq_zero_or_pos with rfl | h0
    · simp
    · exact one_le_pow₀ (le_trans (by exact_mod_cast h0) h1)
  refine ⟨hC'.trans h1, ?_, (pow_le_pow_right₀ hl hC).trans h3⟩
  rcases C'.eq_zero_or_pos with rfl | h0
  · simpa using hl
  · exact (pow_le_pow_right₀ (le_trans (by exact_mod_cast h0) (hC'.trans h1)) hC).trans h2
private theorem w062200 : v620471.HasBasis (fun _ => True) fun C => {s : Sc | s.w668408 C} :=
  hasBasis_iInf_principal fun a b =>
    ⟨max a b, fun _ h => h.mono (le_max_left _ _), fun _ h => h.mono (le_max_right _ _)⟩
theorem w412563 {p : Sc → Prop} : (∀ᶠ s in v620471, p s) ↔ ∃ C, ∀ s : Sc, s.w668408 C → p s := by
  simp [w062200.eventually_iff]
theorem w375901 (C : ℕ) : ∀ᶠ s : Sc in v620471, s.w668408 C := w412563.2 ⟨C, fun _ h => h⟩
theorem w028810 (c : ℝ) : ∀ᶠ s : Sc in v620471, c ≤ s.t :=
  w412563.2 ⟨⌈c⌉₊, fun _ h => (Nat.le_ceil c).trans h.1⟩
private theorem w189020 {c x y : ℝ} {a : ℕ} (hc : c ≤ x) (hx : 0 ≤ x) (h : x ^ (a + 1) ≤ y) :
    c * x ^ a ≤ y :=
  ((mul_le_mul_of_nonneg_right hc (pow_nonneg hx a)).trans_eq (pow_succ' x a).symm).trans h
theorem w861565 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.t ^ a ≤ s.lam := by
  filter_upwards [w028810 c, w375901 (a + 1)] with s h1 h2
  exact w189020 h1 (le_trans (by positivity) h2.1) h2.2.1
theorem w194841 (c : ℝ) : ∀ᶠ s : Sc in v620471, c ≤ s.lam :=
  (w861565 c 0).mono fun s h => by simpa using h
theorem w687751 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.lam ^ a ≤ s.J := by
  filter_upwards [w194841 c, w375901 (a + 1)] with s h1 h2
  exact w189020 h1 ((pow_nonneg (le_trans (by positivity) h2.1) _).trans h2.2.1) h2.2.2
theorem w163605 (c : ℝ) : ∀ᶠ s : Sc in v620471, c ≤ s.J := (w687751 c 0).mono fun s h => by simpa using h
theorem w580555 : ∀ᶠ s : Sc in v620471, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [w375901 2] with s ⟨h1, h2, h3⟩
  have w860464 : (2 : ℝ) ≤ s.t := by simpa using h1
  exact ⟨w860464, by nlinarith, by nlinarith [show (1 : ℝ) ≤ s.lam by nlinarith]⟩
private theorem w107971 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a := by
  rw [show c * x ^ b * x⁻¹ ^ (a + b + 1) = c / x * x⁻¹ ^ a by
    simp only [inv_pow, pow_add, pow_one]; field_simp]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hx).2 hc)
theorem w739528 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.t ^ b * s.w485201 (a + b + 1) ≤ s.w485201 a := by
  filter_upwards [w028810 c, w580555] with s h1 h2
  exact w107971 (by linarith [h2.1]) h1 b a
theorem w665127 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.lam ^ b * s.w109547 (a + b + 1) ≤ s.w109547 a := by
  filter_upwards [w194841 c, w580555] with s h1 h2
  exact w107971 (by linarith [h2.1, h2.2.1]) h1 b a
theorem w639933 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in v620471, c * s.w109547 1 ≤ s.w485201 a := by
  filter_upwards [w861565 c a, w580555] with s h1 h2
  simp only [Sc.w485201, Sc.w109547, pow_one, inv_pow, ← div_eq_mul_inv]
  rwa [div_le_iff₀ (by linarith [h2.1, h2.2.1]), inv_mul_eq_div,
    le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
theorem w825825 (a : ℕ) : ∀ᶠ s : Sc in v620471, 1 ≤ s.w485201 a * s.lam := by
  filter_upwards [w861565 1 a, w580555] with s h1 h2
  rw [Sc.w485201, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
  simpa using h1
private theorem w956329 {x : ℝ} (h : 1 ≤ x) : (∀ a, 0 < x⁻¹ ^ a) ∧ Antitone (x⁻¹ ^ ·) :=
  ⟨fun a => pow_pos (inv_pos.2 (by linarith)) a, fun _ _ hmn =>
    pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h) hmn⟩
theorem w705811 :
    ∀ᶠ s : Sc in v620471, (∀ a, 0 < s.w485201 a) ∧ Antitone s.w485201 ∧ (∀ a, 0 < s.w109547 a) ∧ Antitone s.w109547 := by
  filter_upwards [w580555] with s h
  exact ⟨(w956329 (by linarith [h.1])).1, (w956329 (by linarith [h.1])).2,
    (w956329 (by linarith [h.1, h.2.1])).1, (w956329 (by linarith [h.1, h.2.1])).2⟩
theorem w537993 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in v620471, 20 * s.t ≤ s.w637976 n C₀ ∧
    s.w637976 n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧
      (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.v929462 n C₀ := by
  filter_upwards [w580555, w163605 (2 ^ (n + 3))] with s h1 h2
  have w513829 : 2 ≤ s.J := by linarith [h1.1, h1.2.1, h1.2.2]
  have hK : 0 < s.J ^ ((n + 4) * C₀ + 20) := pow_pos (by linarith) _
  have hb : s.J ^ ((n + 4) * C₀ + 20) ≤ s.v929462 n C₀ := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · calc 20 * s.t ≤ (((n + 4) * C₀ + 20 : ℕ) : ℝ) * s.t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (by linarith [h1.1])
      _ = Real.log (s.J ^ ((n + 4) * C₀ + 20)) := by rw [Real.log_pow]; rfl
      _ ≤ s.w637976 n C₀ := Real.log_le_log hK hb
  · calc s.w637976 n C₀ ≤ Real.log (s.J ^ ((n + 4) * C₀ + 20 + 1)) := by
          refine Real.log_le_log (hK.trans_le hb) ?_
          have : (s.v929462 n C₀ : ℝ) < s.J ^ ((n + 4) * C₀ + 20) + 1 := Nat.ceil_lt_add_one hK.le
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left w513829 hK.le, one_le_pow₀ (show 1 ≤ s.J by linarith)
            (n := (n + 4) * C₀ + 20)]
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow]; push_cast; ring_nf; rfl
  · calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * s.J ^ (C₀ * (n + 3) + 20) := by ring
      _ ≤ s.J ^ C₀ * s.J ^ (C₀ * (n + 3) + 20) := by
          gcongr
          exact h2.trans (le_self_pow₀ (by linarith) (by omega))
      _ = s.J ^ ((n + 4) * C₀ + 20) := by ring
      _ ≤ s.v929462 n C₀ := hb
theorem w138294 {p : Sc → Prop} (h : ∀ᶠ s in v620471, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := w412563.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).bound one_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop (C + 2), eventually_ge_atTop 0]
    with J w513829 hL w632629 l w239942 w667311
  have hL2 : (2 : ℝ) ≤ Real.log J := le_trans (by simp) hL
  have w800715 : Real.log J ^ C ≤ l := by
    refine le_trans ?_ w239942
    rw [le_div_iff₀ two_pos]
    calc Real.log J ^ C * 2 ≤ Real.log J ^ C * Real.log J := by gcongr
      _ = Real.log J ^ (C + 1) := (pow_succ _ _).symm
      _ ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
  refine hC ⟨J, l⟩ ⟨by show (C : ℝ) ≤ Real.log J; linarith, w800715, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C :=
      pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ _).trans w800715) w667311 C
    _ = Real.log J ^ (b * C) := (pow_mul _ _ _).symm
    _ ≤ J := (le_abs_self _).trans (by simpa [abs_of_nonneg w632629] using w513829)
def w353565 (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem w353565.v359705 (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : w353565 C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem w353565.w635013 {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : w353565 C₀ J, p.1.1 = q := by
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨⟨⟨p, hp⟩, h1, h2⟩, rfl⟩
    exact ⟨⟨h1, (Nat.le_floor_iff' hp.ne_zero).2 h2⟩, hp⟩
theorem w353565.v327114 (C₀ : ℕ) (J : ℝ) : Finite (w353565 C₀ J) :=
  Finite.of_injective (β := (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime)
    (fun p => ⟨p.1.1, w353565.w635013.2 ⟨p, rfl⟩⟩)
    fun _ _ h => w353565.v359705 C₀ J (congrArg Subtype.val h :)
instance (C₀ : ℕ) (J : ℝ) : Finite (w353565 C₀ J) := w353565.v327114 C₀ J
def w716020 (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem w353565.v728609 {C₀ : ℕ} {J : ℝ} (T : Finset (w353565 C₀ J)) : T.card ≤ w716020 C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => w353565.w635013.2 ⟨p, rfl⟩)
    (w353565.v359705 C₀ J).injOn
def w953472 {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : w353565 C₀ J → Prop) : Prop :=
  ∃ w757149 : Finset ℕ, (w757149.card : ℝ) ≤ ε * w716020 C₀ J ∧ ∀ p : w353565 C₀ J, p.1.1 ∉ w757149 → Q p
namespace w953472
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : w353565 C₀ J → Prop}
theorem v586705 (hε : 0 ≤ ε) (h : ∀ p, Q p) : w953472 ε Q :=
  ⟨∅, by simpa using mul_nonneg hε (Nat.cast_nonneg (w716020 C₀ J)), fun p _ => h p⟩
theorem mono (h : w953472 ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : w953472 ε' Q' :=
  let ⟨w757149, hb, hq⟩ := h
  ⟨w757149, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (hq p hp)⟩
theorem w370394 (T : Finset (w353565 C₀ J)) (hT : (T.card : ℝ) ≤ ε * w716020 C₀ J)
    (h : ∀ p ∉ T, Q p) : w953472 ε Q :=
  ⟨T.image fun p => p.1.1, (Nat.cast_le.2 Finset.card_image_le).trans hT,
    fun p hp => h p fun hT' => hp (Finset.mem_image_of_mem _ hT')⟩
theorem v873474 (h : w953472 ε Q) (h' : w953472 ε' Q') : w953472 (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, hq⟩ := h
  obtain ⟨b', hb', hq'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · calc ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ (ε + ε') * w716020 C₀ J := by rw [add_mul]; exact add_le_add hb hb'
  · simp only [Finset.mem_union, not_or] at hp
    exact ⟨hq p hp.1, hq' p hp.2⟩
theorem w104199 {N : ℕ} {Q : Fin N → w353565 C₀ J → Prop} (h : ∀ i, w953472 ε (Q i)) :
    w953472 (N * ε) fun p => ∀ i, Q i p := by
  choose w757149 hb hq using h
  refine ⟨Finset.univ.biUnion w757149, ?_,
    fun p hp i => hq i p fun h => hp (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)⟩
  calc ((Finset.univ.biUnion w757149).card : ℝ) ≤ ∑ i, ((w757149 i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * w716020 C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * w716020 C₀ J := by simp; ring
theorem w284972 (h : w953472 ε Q) (hε : ε < 1) (hn : 0 < w716020 C₀ J) : ∃ p, Q p := by
  obtain ⟨w757149, hb, hq⟩ := h
  have : w757149.card < w716020 C₀ J := mod_cast hb.trans_lt (mul_lt_of_lt_one_left (mod_cast hn) hε)
  obtain ⟨q, hq', hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  obtain ⟨p, rfl⟩ := w353565.w635013.1 hq'
  exact ⟨p, hq p hqb⟩
theorem w215697 (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B)
    (hB : 2 * B ≤ ε * δ * w716020 C₀ J) :
    w953472 (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (w353565 C₀ J)
  set T := Finset.univ.filter fun p : w353565 C₀ J => δ < f p.1
  refine w370394 T ?_ fun p hp => by simpa [T] using hp
  have key : (T.card : ℝ) * (δ / 2) ≤ B := calc
    (T.card : ℝ) * (δ / 2) = ∑ _p ∈ T, δ / 2 := by simp
    _ ≤ ∑ p ∈ T, f p.1 * Real.log (p.1 : ℕ) := Finset.sum_le_sum fun p hp => by
        have hf : δ < f p.1 := (Finset.mem_filter.1 hp).2
        have hl : Real.log 2 ≤ Real.log (p.1 : ℕ) :=
          Real.log_le_log two_pos (by exact_mod_cast p.1.2.two_le)
        nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_left hl hδ.le]
    _ = ∑ q ∈ T.image (·.1), f q * Real.log (q : ℕ) :=
        (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
          fun _ _ _ _ => Subtype.ext).symm
    _ ≤ B := h _
  nlinarith
theorem w162647 {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * w716020 C₀ J) :
    w953472 (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m :=
  ⟨m.natAbs.primeFactors, (w816080.w267459 (Int.natAbs_ne_zero.2 hm)).trans
      (by simpa using h),
    fun p hp hd => hp (Nat.mem_primeFactors.2
      ⟨p.1.2, Int.ofNat_dvd_left.1 hd, Int.natAbs_ne_zero.2 hm⟩)⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → w353565 C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀)
    (hε : 0 < ε) (hB : w953472 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ w953472 (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (w353565 C₀ J)
  set G := Finset.univ.filter fun p : w353565 C₀ J => (𝔼 θ, f θ p) ≤ B
  obtain ⟨θ, h1, h2⟩ := w816080.w869970 f₀ (fun θ => ∑ p ∈ G, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ (B := G.card * B) (by
      rw [Finset.expect_sum_comm]
      simpa using Finset.sum_le_sum fun p (hp : p ∈ G) =>
        (by simpa [G] using hp : (𝔼 θ, f θ p) ≤ B))
  refine ⟨θ, h1, ?_⟩
  rcases lt_or_ge B 0 with hB0 | hB0
  · exact hB.mono (by linarith) fun p hp =>
      absurd (Finset.expect_nonneg fun θ _ => h θ p) (by linarith)
  refine ((w370394 (G.filter fun p : w353565 C₀ J => 3 * B / ε < f θ p) ?_
    (Q := fun p => (𝔼 θ, f θ p) ≤ B → f θ p ≤ 3 * B / ε) ?_).v873474 hB).mono le_rfl
      fun p hp => hp.1 hp.2
  · refine w816080.w013898 G _ (fun p _ => h θ p) (by positivity) (by positivity) ?_
    calc ∑ p ∈ G, f θ p ≤ 3 * (G.card * B) := h2
      _ ≤ 3 * (w716020 C₀ J * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast w353565.v728609 G) hB0) (by norm_num)
      _ = 3 * B / ε * (ε * w716020 C₀ J) := by field_simp
  · exact fun p hp w386718 => by simpa [G, w386718] using hp
end w953472
theorem w082124 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, s.J ^ 9 ≤ w716020 C₀ s.J := by
  filter_upwards [w163605 (361 ^ 2)] with s w513829
  have hx : s.J ^ 10 ≤ s.J ^ C₀ := pow_le_pow_right₀ (le_trans (by norm_num) w513829) h
  have h2 : (2 : ℝ) ≤ s.J ^ C₀ :=
    le_trans (by linarith) ((le_self_pow₀ (le_trans (by norm_num) w513829) (by norm_num)).trans hx)
  refine (w816080.w104838 (n := ⌊s.J ^ C₀⌋₊) w513829 (hx.trans ?_)).trans
    (Nat.cast_le.2 (Finset.card_le_card ?_))
  · linarith [Nat.lt_floor_add_one (s.J ^ C₀)]
  · intro q hq
    simp only [w816080.w440245, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    refine ⟨⟨Nat.ceil_le.2 ((Nat.lt_floor_add_one _).le.trans ?_), Nat.le_floor ?_⟩, hq.2⟩
    · exact_mod_cast Nat.succ_le_of_lt hq.1.1
    · calc (q : ℝ) ≤ (2 * ⌊s.J ^ C₀⌋₊ : ℕ) := by exact_mod_cast hq.1.2
        _ ≤ 2 * s.J ^ C₀ := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ s.J ^ C₀)]
theorem w759494 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, 0 < w716020 C₀ s.J := by
  filter_upwards [w082124 h, w580555] with s h1 h2
  exact_mod_cast (pow_pos (by linarith [h2.1, h2.2.1, h2.2.2]) 9).trans_le h1
end w357961.w080701
