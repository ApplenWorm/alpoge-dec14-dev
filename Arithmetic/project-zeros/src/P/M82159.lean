module

public import P.M26907
public import P.M95856
public import P.M13864

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w117123.w053390

open w883580 w883580.Field w357961 w357961.w080701 w903466

theorem w457583 (u s a l : ℝ) (hs : 0 < s) (K : ℕ) :
    ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card ≤ ⌈l / s⌉₊ := by
  classical
  rcases ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · have hi₀ := Finset.min'_mem _ h
    have hsub : (Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l) ⊆
        Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊) := by
      intro i hi
      have h1 := Finset.min'_le _ i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have w918091 := (Finset.mem_filter.1 hi₀).2
      rw [Finset.mem_Ico]
      refine ⟨h1, ?_⟩
      have he : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s = (u + i * s) - (u + (Finset.min' _ h : ℕ) * s) := by ring
      have h2 : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s < l := by rw [he]; linarith [hi'.2, w918091.1]
      have h3 : (i : ℝ) - (Finset.min' _ h : ℕ) < l / s := by rw [lt_div_iff₀ hs]; linarith
      have h4 : (i : ℝ) < (Finset.min' _ h : ℕ) + (⌈l / s⌉₊ : ℕ) := by linarith [Nat.le_ceil (l / s)]
      exact_mod_cast h4
    calc _ ≤ (Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈l / s⌉₊ := by simp

theorem w561771 (u s a l M : ℝ) (hs : 0 < s) (K : ℕ) (f : ℕ → ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, f i ≤ M) (hz : ∀ i : ℕ, ¬ (a ≤ u + i * s ∧ u + i * s < a + l) → f i = 0) :
    ∑ i ∈ Finset.range K, f i ≤ ⌈l / s⌉₊ * M := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)
    (fun i _ hi => by by_contra h; exact hi (hz i h))]
  calc _ ≤ ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card • M :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)
    _ ≤ ⌈l / s⌉₊ * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast w457583 u s a l hs K) hM

theorem w017290 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i ∈ s, f i ≤ M) (w313712 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) : ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases w264725 : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero w264725]; exact hM
  · push_neg at w264725
    obtain ⟨i, hi, w713276⟩ := w264725
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => w313712 i hi j hj (Ne.symm hji) w713276)]
    exact hle i hi

theorem w585572 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) (v : ℝ) :
    w697876 η ψ s v = if ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ then
      ψ ((⌊v / (η / M₀)⌋.toNat - s * M₀) / M₀) else 0 := by
  have hM' : (0 : ℝ) < M₀ := by exact_mod_cast hM
  have w806057 : v / (η / M₀) = v * M₀ / η := by field_simp
  unfold w697876
  have hiff : (s : ℝ) * η ≤ v ↔ ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ := by
    rw [Int.le_floor, w806057, le_div_iff₀ hη]; push_cast
    constructor <;> intro h <;> nlinarith
  by_cases h : (s : ℝ) * η ≤ v
  · rw [if_pos h, if_pos (hiff.1 h)]
    congr 1
    have h1 : (v - s * η) / η = (v / (η / M₀) - ((s * M₀ : ℕ) : ℝ)) / (M₀ : ℝ) := by
      push_cast; field_simp
    rw [h1, Nat.floor_div_natCast, ← Int.floor_toNat, Int.floor_sub_natCast]
    congr 1
    generalize s * M₀ = k
    omega
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem w846364 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) :
    w425501 (η / M₀) (w697876 η ψ s) := by
  intro u
  have he : 0 < η / M₀ := div_pos hη (by exact_mod_cast hM)
  rw [w585572 η ψ s M₀ hη hM u, w585572 η ψ s M₀ hη hM, mul_div_cancel_left₀ _ he.ne',
    Int.floor_intCast]

theorem w005888 (η β₀ : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) (u : ℝ) (h : w697876 η ψ s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold w697876 at h
  split_ifs at h with hs
  swap
  · exact absurd rfl h
  refine ⟨hs, ?_, ⟨_, h⟩⟩
  have h1 : ¬ β₀ < ((⌊(u - s * η) / η⌋₊ : ℕ) + 1) * η := fun h' => h (hz _ h')
  have h2 := Nat.lt_floor_add_one ((u - s * η) / η)
  rw [div_lt_iff₀ hη] at h2
  push_neg at h1
  linarith

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}

theorem w397922 (w231743 : w177254 L β₀ A a c B) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ w231743.w664428 b τ u := by
  unfold w177254.w664428 w738418
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold w697876; split_ifs <;> positivity

theorem w723283 (w231743 : w177254 L β₀ A a c B) (hη : 0 < w231743.η) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) {u : ℝ}
    (hu : u < 0 ∨ Real.log w231743.x ≤ u) : w231743.w664428 b τ u = 0 := by
  unfold w177254.w664428 w738418
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra h
  obtain ⟨h1, h2, -⟩ := w005888 w231743.η β₀ _ _ hη (fun j hj => by simp [w231743.ψ_zero ν τ j hj]) u h
  have h3 := w231743.w944765 ν
  have h4 : (0 : ℝ) ≤ (w231743.start ν : ℝ) * w231743.η := by positivity
  rcases hu with hu | hu <;> linarith

theorem w565845 (w231743 : w177254 L β₀ A a c B) (hη : 0 < w231743.η) (hx : 0 ≤ w231743.x) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L)
    (u : ℝ) : w231743.w664428 b τ u ≤ w231743.x := by
  unfold w177254.w664428 w738418
  refine w017290 _ _ _ hx (fun ν _ => ?_) (fun ν hν ν' hν' w713276 h0 => ?_)
  · unfold w697876; split_ifs
    · exact le_trans (Nat.cast_le.2 (w231743.w267505 ν τ _)) (w231743.num_le ν)
    · exact hx
  · by_contra h1
    obtain ⟨a1, a2, a3⟩ := w005888 w231743.η β₀ _ _ hη (fun j hj => by simp [w231743.ψ_zero ν τ j hj]) u h0
    obtain ⟨w747348, w583709, w462446⟩ := w005888 w231743.η β₀ _ _ hη (fun j hj => by simp [w231743.ψ_zero ν' τ j hj]) u h1
    have hb : w231743.w683382 ν = w231743.w683382 ν' := by rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hν').2]
    obtain ⟨j, hj⟩ := a3
    obtain ⟨j', hj'⟩ := w462446
    rcases w231743.w560302 ν ν' w713276 hb τ ⟨j, fun h => hj (by simp [h])⟩ ⟨j', fun h => hj' (by simp [h])⟩ with h | h <;>
      linarith

theorem w083456 (w231743 : w177254 L β₀ A a c B) (hη : 0 < w231743.η) (M₀ : ℕ) (hM : 0 < M₀) (b : Fin w231743.I)
    (τ : L ≃ₐ[ℚ] L) : w425501 (w231743.η / M₀) (w231743.w664428 b τ) := by
  intro u
  unfold w177254.w664428 w738418
  exact Finset.sum_congr rfl fun ν _ => w846364 w231743.η _ _ M₀ hη hM u

theorem w843734 {K₀ Q cH w908345 w402844 w066321 : ℕ} {w231743 : w177254 L β₀ A a c B} (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)
    (hη : 0 < R.w253013) (w387727 : R.w253013 ≤ 1 / 10) (hL : 0 ≤ R.w388437) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b), R.S k τ v =
      w231743.w664428 b τ v + v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) τ v := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold w177254.w664428 w738418
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : w231743.w683382 ν = b <;> simp [h, w497097.w600635, w497097.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [w497097.w600635, hb'])
      (by simp)]
    simp only [w497097.w600635, w497097.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) i τ v) R.v958648]
    exact w771981 hη w387727 hL τ v

end Block

section w167928

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}
  {K₀ Q cH w908345 w402844 w066321 : ℕ} {w231743 : w177254 L β₀ A a c B}

theorem w702425 {X : Type*} (S T : X → Prop)
    (h : (Nat.card {x // S x ∧ T x} : ℝ) / Nat.card {x // S x} = 1) (x : X) (hx : S x) : T x := by
  have hden : Nat.card {x // S x} ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have heq : Nat.card {x // S x ∧ T x} = Nat.card {x // S x} := by
    have h1 := (div_eq_one_iff_eq (by exact_mod_cast hden)).1 h
    exact_mod_cast h1
  haveI : Finite {x // S x} := Nat.finite_of_card_ne_zero hden
  have hinj : Function.Injective (fun y : {x // S x ∧ T x} => (⟨y.1, y.2.1⟩ : {x // S x})) :=
    fun y z hyz => Subtype.ext (congrArg (fun w : {x // S x} => w.1) hyz)
  obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.ge).2 ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  exact this ▸ y.2.2

theorem w520247 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) :
    (R.L' p).w196953 = 1 := by
  have : Fact ((p.1.1.P : ℕ)).Prime := ⟨p.1.1.P.2⟩
  have hs := R.w116731
  rw [← hp] at hs
  unfold w761053 at hs
  split_ifs at hs with hc
  swap
  · norm_num at hs
  have w441061 := w791498 (p.1.1.P : ℕ) p.1.1.ι
  have w354018 := w702425 _ _ hs (RingHom.ker p.1.1.ι) ⟨w441061.1.isPrime, w441061.2⟩
  have h1 := (w420030 (p.1.1.P : ℕ) p.1.1.ι 1).2 w354018
  obtain ⟨σ, -, huniq⟩ := w820320 (L := L) (p.1.1.P : ℕ) hc.2 p.1.1.ι
  rw [huniq _ (R.L' p).frob, huniq 1 h1]

theorem w368359 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ w231743.x)
    (p : R.supp) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
      R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (w231743.w246276 : ℝ) / 2 := by
  set E' := (|a| + 12) * (cH : ℝ) + 10 * (|a| + 8) with w745764
  have w014627 : 0 ≤ E' := by positivity
  have hx1 : 1 ≤ w231743.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < w231743.x := by linarith
  have ht : 12 + 4 * E' ≤ Real.log w231743.x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.w309291
  have w365556 : 0 < R.w253013 := div_pos hη (by linarith)
  have w272514 : R.w253013 ≤ 1 / 10 := by
    have : R.w253013 ≤ w231743.η := div_le_self hη.le hM
    linarith [w231743.w551512]
  have hq₀ : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
  have w800729 : 0 ≤ R.w388437 := Real.log_nonneg (by linarith)
  have w460004 : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (R.pl p.1 p.2).w982104
  have w356582 : 1 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  set s := Real.log ((R.L' p).P : ℝ) with hs
  have hs1 : 1 < s := lt_of_lt_of_le w356582 (Real.log_le_log (by norm_num) w460004)
  have hs0 : 0 < s := by linarith
  rw [Finset.sum_congr rfl (fun i _ => w843734 R w365556 w272514 w800729 b _ _), Finset.sum_add_distrib]
  have hA := w561771 u s 0 (Real.log w231743.x) w231743.x hs0 ((R.L' p).w646443 + 1)
    (fun i => w231743.w664428 b ((R.L' p).w196953 ^ i * τ) (u + i * s)) hx0.le
    (fun i => w565845 w231743 hη hx0.le b _ _)
    (fun i hi => w723283 w231743 hη b _ (by
      by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩))
  have hB := w561771 u s R.w388437 R.w388437 (w231743.sc.n : ℝ) hs0 ((R.L' p).w646443 + 1)
    (fun i => v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) ((R.L' p).w196953 ^ i * τ) (u + i * s)) (by positivity)
    (fun i => w287663 (fun τ u => w397922 w231743 b τ u) _ _)
    (fun i hi => w693939 w365556 _ (by
      by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩))
  have hceil : ∀ l : ℝ, 0 ≤ l → (⌈l / s⌉₊ : ℝ) ≤ l + 1 := fun l hl => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hl hs0.le)).le
    have h2 : l / s ≤ l := div_le_self hl hs1.le
    linarith
  have w391107 : R.w388437 ≤ 1 + E' * Real.log w231743.x := by
    unfold w497097.w388437
    have h1 := R.w993878
    have hE : (a + 12) * cH + 10 * (a + 8) ≤ E' := by
      have : a ≤ |a| := le_abs_self a
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 : w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ w231743.x ^ E' := Real.rpow_le_rpow_of_exponent_le hx1 hE
    have h3 : Real.log R.q₀ ≤ Real.log (2 * w231743.x ^ E') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h3
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hn : (w231743.sc.n : ℝ) ≤ w231743.x + 1 := by rw [w231743.w370779.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have w143865 : (0 : ℝ) ≤ w231743.sc.n := Nat.cast_nonneg _
  have hm : w231743.x * Real.log w231743.x ^ 2 ≤ (w231743.w246276 : ℝ) := Nat.le_ceil _
  have w970366 := hceil (Real.log w231743.x) (by linarith)
  have w536415 := hceil R.w388437 w800729
  have w846707 : 0 ≤ Real.log w231743.x := by linarith
  have key : Real.log w231743.x + 1 + 2 * (2 + E' * Real.log w231743.x) ≤ Real.log w231743.x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) w846707, mul_nonneg w014627 w846707]
  calc _ ≤ (⌈Real.log w231743.x / s⌉₊ : ℝ) * w231743.x + ⌈R.w388437 / s⌉₊ * (w231743.sc.n : ℝ) := by
        simpa using add_le_add hA hB
    _ ≤ (Real.log w231743.x + 1) * w231743.x + (2 + E' * Real.log w231743.x) * (2 * w231743.x) := by
        refine add_le_add (mul_le_mul_of_nonneg_right w970366 hx0.le) ?_
        exact mul_le_mul (by linarith) (by linarith) w143865 (by positivity)
    _ ≤ w231743.x * Real.log w231743.x ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left key hx0.le]
    _ ≤ _ := by linarith

theorem w735413 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ w231743.x)
    (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
      R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ w231743.sc.n := by
  have hx1 : 1 ≤ w231743.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < w231743.x := by linarith
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.w309291
  have w365556 : 0 < R.w253013 := div_pos hη (by linarith)
  have w272514 : R.w253013 ≤ 1 / 10 := by
    have : R.w253013 ≤ w231743.η := div_le_self hη.le hM
    linarith [w231743.w551512]
  have hq₀ : (1 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.one_lt
  have w800729 : 0 ≤ R.w388437 := Real.log_nonneg hq₀.le
  have w445726 : 0 < R.w388437 := Real.log_pos hq₀
  have hxq : w231743.x ≤ R.q₀ := by
    have ha := R.w128842
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hx1 hE
    rw [Real.rpow_one] at h2
    exact h2.trans R.w313123
  have w922451 : Real.log w231743.x ≤ R.w388437 := Real.log_le_log hx0 hxq
  have hxn : w231743.x ≤ w231743.sc.n := by rw [w231743.w370779.n_eq]; exact Nat.le_ceil _
  have hFn : ∀ τ u, w231743.w664428 b τ u ≤ w231743.sc.n := fun τ u => (w565845 w231743 hη hx0.le b τ u).trans hxn
  have w617340 := w520247 R p hp
  have hPL : Real.log ((R.L' p).P : ℝ) = R.w388437 := by
    rw [show (R.L' p).P = R.q₀ from hp]; rfl
  rw [w617340, hPL]
  simp only [one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun i _ => w843734 R w365556 w272514 w800729 b _ _), Finset.sum_add_distrib]
  have hg := w561771 (u - R.w388437) R.w388437 0 R.w388437 (w231743.sc.n : ℝ) w445726 ((R.L' p).w646443 + 2)
    (fun i => w231743.w664428 b τ (u - R.w388437 + i * R.w388437) +
      v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) τ (u - R.w388437 + i * R.w388437 + R.w388437)) (by positivity)
    (fun i => w484274 w365556 hFn (fun τ => w083456 w231743 hη R.M₀ R.w309291 b τ) τ _)
    (fun i hi => by
      have h1 : w231743.w664428 b τ (u - R.w388437 + i * R.w388437) = 0 := w723283 w231743 hη b τ (by
        by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩)
      have h2 : v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) τ (u - R.w388437 + i * R.w388437 + R.w388437) = 0 :=
        w693939 w365556 τ (by
          by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [h1, h2, add_zero])
  rw [div_self w445726.ne', Nat.ceil_one, Nat.cast_one, one_mul, Finset.sum_add_distrib] at hg
  have hA : ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), w231743.w664428 b τ (u + i * R.w388437) ≤
      ∑ i ∈ Finset.range ((R.L' p).w646443 + 2), w231743.w664428 b τ (u - R.w388437 + i * R.w388437) := by
    rw [Finset.sum_range_succ' (fun i : ℕ => w231743.w664428 b τ (u - R.w388437 + i * R.w388437))]
    have e : ∀ i : ℕ, u - R.w388437 + ((i + 1 : ℕ) : ℝ) * R.w388437 = u + i * R.w388437 := fun i => by push_cast; ring
    simp only [e]
    linarith [w397922 w231743 b τ (u - R.w388437 + ((0 : ℕ) : ℝ) * R.w388437)]
  have hB : ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) τ (u + i * R.w388437) ≤
      ∑ i ∈ Finset.range ((R.L' p).w646443 + 2),
        v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) τ (u - R.w388437 + i * R.w388437 + R.w388437) := by
    rw [Finset.sum_range_succ _ ((R.L' p).w646443 + 1)]
    have e : ∀ i : ℕ, u - R.w388437 + (i : ℝ) * R.w388437 + R.w388437 = u + i * R.w388437 := fun i => by ring
    simp only [e]
    linarith [w842339 (η' := R.w253013) (L := R.w388437) hFn τ (u + (((R.L' p).w646443 + 1 : ℕ) : ℝ) * R.w388437)]
  linarith

end w167928

end w920300.w117123.w053390
