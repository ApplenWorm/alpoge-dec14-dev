module

public import P.M03152
public import P.M00077
public import P.M88168
public import P.M79457
public import P.M60564
public import P.M74885
public import P.M57271
public import P.M68519
public import P.M81092
public import P.M51770
public import P.M14891
public import P.M72007
public import P.M56030
public import P.M05796

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def v153280 (n : ℕ) : ℕ := 50 * n

def w226739 (N n M : ℕ) : ℝ≥0 := Real.toNNReal (((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))

def w589752 (q g : ℕ) (S : ℝ) : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * g)

def w678359 (q g : ℕ) (S m : ℝ) : ℕ := w589752 q g S * ⌈m⌉₊ * ⌈m⌉₊

def w031808 (d n : ℕ) : ℕ := d * (v153280 n * (v153280 n + 1) / 2 + (v153280 n + 1) * n)

def w761646 (d n : ℕ) (c₀ w721935 S h ν w189078 : ℝ) (eL : ℝ) : ℝ :=
  w031808 d n * (c₀ * w721935) + S ^ 30 + S ^ 31 +
    w189078 * (h / c₀ * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40

def w194418 (d n : ℕ) (w673289 S : ℝ) : ℝ := w031808 d n * (w673289 + 1 / S) + 1 / S + 1 / S + 1 / S + 1 / S

def w106401 (g : ℕ) (Θ c₀ w384032 S : ℝ) : ℝ := (2 : ℝ) ^ g / Θ * (w384032 + g * S ^ 46) / c₀

def w715665 (g : ℕ) (Θ c₀ eL S ρ : ℝ) : ℝ := 3 * ((2 : ℝ) ^ g / Θ * (eL + 3 * g / S) + 1 / S) / c₀ + ρ + 1

open Classical in
def w915061 (w₀ : w178017 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) then
    Classical.choose (w482450 w₀ hϖ.1 hϖ.2.1 hϖ.2.2)
  else 0

open Classical in
def w494630 (w₀ : w178017 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ then
    Classical.choose (w415031 w₀ hϖ.1 hϖ.2)
  else 0

abbrev w568353 (n g : ℕ) : Type := {x : Fin (v153280 n + 1) × Fin (2 ^ g) // x ∈ w740294 n (v153280 n) (2 ^ g) (64 * n)}

abbrev w518888 (n g : ℕ) : Type := {x : Fin (v153280 n + 1) × Fin (2 ^ g) // x ∉ w740294 n (v153280 n) (2 ^ g) (64 * n)}

def w924283 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × w568353 n g)

def w178955 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × w518888 n g)

def w606557 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) : Fin (w924283 N n M g) → ℤ → ℕ := fun t k =>
  f ((Fintype.equivFin _).symm t).1.1 k - ((Fintype.equivFin _).symm t).1.2.1

def w747806 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x : ℝ) : Fin (w178955 N n M g) → Bool → ℤ → ℕ :=
  fun t b =>
    w538708 (slice (2 ^ g) (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 ((Fintype.equivFin _).symm t).1
        (if b then ((Fintype.equivFin _).symm t).2.1.1 else Fin.rev ((Fintype.equivFin _).symm t).2.1.1))
      ((Fintype.equivFin _).symm t).2.1.2) 1 η ⌈x⌉₊

structure w131981 (w : w178017 L) (sc : w816080) (h : ℝ) (n N M : ℕ) (f : Fin N → ℤ → ℕ) (β₀ η : ℝ) (q g : ℕ)
    (S G : ℝ) (w₀ : w178017 L) (ϖ : 𝓞 L) (m : ℝ) : Prop where
  host : w.tov166225 = w₀.tov166225
  reg : w.w913560 sc.ω S G
  ST : S ≤ sc.T
  w560378 : sc.e ≤ S⁻¹ ^ 14
  w934701 : sc.τ ≤ v918804 S
  w926837 : w.w809109 ≤ sc.T
  w247121 : w875043 sc.ω sc.n n f β₀ h η
  hS : S ^ 12 ≤ h
  hG : h / (w226739 N n M : ℝ) ≤ G
  card : ((N * n * M * (v153280 n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S
  w332101 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)
  w762454 : 10 ≤ g
  w963530 : η ≤ 1 / (2 : ℝ) ^ g
  w641148 : w524132 sc.ω S sc.n q
  w493516 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * Real.log (w678359 q g S m) ≤ S
  w425097 : ∀ P ∈ sc.ω.S, max (w915061 w₀ ϖ) (w494630 w₀ ϖ) ≤ (P : ℝ) ∧ v153280 n < (P : ℕ)
  w403858 : w494630 w₀ ϖ ^ v153280 n * S ^ 30 ≤ m ∧ (4 : ℝ) ^ v153280 n * S ^ 30 ≤ m
  gen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤
  conj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ
  node : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)

def w676437 (N n M g : ℕ) :
    ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × Fin (2 ^ g) ≃ Fin (w924283 N n M g) ⊕ Fin (w178955 N n M g) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.sumCompl (· ∈ w740294 n (v153280 n) (2 ^ g) (64 * n))).symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Fintype.equivFin ((Fin N × Fin n × Fin M) × w568353 n g))
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)))))

theorem w588915 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∈ w740294 n (v153280 n) (2 ^ g) (64 * n)) :
    w676437 N n M g y =
      Sum.inl (Fintype.equivFin ((Fin N × Fin n × Fin M) × w568353 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [w676437, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ w740294 n (v153280 n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem w318999 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∉ w740294 n (v153280 n) (2 ^ g) (64 * n)) :
    w676437 N n M g y =
      Sum.inr (Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [w676437, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ w740294 n (v153280 n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

set_option maxHeartbeats 800000 in
open Classical in
theorem w395860 (w : w178017 L) (sc : w816080) (h : ℝ) {n N M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (q g : ℕ)
    [NeZero q] {S G : ℝ} (w₀ : w178017 L) (ϖ : 𝓞 L) {m : ℝ}
    [NeZero (w678359 q g S m)] (hr : w131981 w sc h n N M f β₀ η q g S G w₀ ϖ m) (τ : L ≃ₐ[ℚ] L)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {w275361 w721935 w673289 ν : ℝ} (w582426 : w275361 ≤ S ^ 7) (w076847 : 0 ≤ w673289) (w684548 : w673289 ≤ 1) (w655617 : 0 ≤ w721935) (w706581 : w721935 ≤ G)
    (hν : 0 ≤ ν)
    (he : (2 : ℝ) ^ g * (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S + 3 * g / S) ≤ 1)
    (w489823 : w761646 (Fintype.card (L ≃ₐ[ℚ] L)) n (w226739 N n M) w721935 S h ν (w915061 w₀ ϖ)
        (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S) + g * S ^ 46 ≤ G)
    (w133543 : (2 : ℝ) ^ g / (64 * n) * (w761646 (Fintype.card (L ≃ₐ[ℚ] L)) n (w226739 N n M) w721935 S h ν (w915061 w₀ ϖ)
        (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S) + g * S ^ 46) ≤ G)
    (w671714 : ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
      (E : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n)),
      w369767 (fun o i => E i o) →
        w225675 (w855193 w P sc.n (fun β i => w226739 N n M • w305071 (n := n) f h η (v153280 n) β i) (fun _ => s) E) ≤ ν)
    (sc' : w816080) (w399353 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (w681963 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ v918804 S)
    (w852486 : ∀ J : ∀ α : Fin N × Fin n × Fin M, w.v886128.w514595 sc' (w678359 q g S m)
        (w189047.w321324 (w189047.w225257 fun k => f α.1 k - α.2.1) h η),
      w.v886128.w839363 J w275361 w721935 w673289)
    (w713276 : Nonempty (∀ α : Fin N × Fin n × Fin M, w.v886128.w514595 sc' (w678359 q g S m)
        (w189047.w321324 (w189047.w225257 fun k => f α.1 k - α.2.1) h η)))
    (x : ℝ) (hnx : sc.n = ⌈x⌉₊)
    (J : ∀ ν : Fin (w924283 N n M g) ⊕ Fin (w178955 N n M g),
      w.w464112 sc q fun τ' => w189047.w321324 (w189047.w225257 (w920300.w154273 L (w606557 f g) (w747806 f g η x) τ ν τ')) h η) :
    w089674 w J (S ^ 3 / w226739 N n M)
      (w106401 g (64 * n) (w226739 N n M)
        (w761646 (Fintype.card (L ≃ₐ[ℚ] L)) n (w226739 N n M) w721935 S h ν (w915061 w₀ ϖ) (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S))
        S)
      (w715665 g (64 * n) (w226739 N n M) (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S) S
          (Real.sqrt (N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (w924283 N n M g + w178955 N n M g)) := by
  classical
  obtain ⟨w767044, w458178, w453760, w312268, w147720, hβ₀, w420040, w800329⟩ := hr.w247121
  have w088852 : (100 : ℝ) ≤ S := hr.reg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have w828293 : (0 : ℝ) ≤ 1 / S := div_nonneg zero_le_one hS0.le
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.w654244]; norm_num)
  have w296089 : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis w.b]
  have w110546 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have w772902 : w915061 w₀ ϖ = Classical.choose (w482450 w₀ hr.gen hr.conj hr.node) := by
    rw [w915061, dif_pos ⟨hr.gen, hr.conj, hr.node⟩]
  have w916902 : w494630 w₀ ϖ = Classical.choose (w415031 w₀ hr.gen hr.conj) := by
    rw [w494630, dif_pos ⟨hr.gen, hr.conj⟩]
  have w800889 : 0 ≤ w915061 w₀ ϖ := by rw [w772902]; exact (Classical.choose_spec (w482450 w₀ hr.gen hr.conj hr.node)).1.le
  have h3 : w678359 q g S m ≠ 0 := NeZero.ne _
  have h1 : w589752 q g S ≠ 0 := fun h0 => h3 (by simp [w678359, h0])
  have hm0 : ⌈m⌉₊ ≠ 0 := fun h0 => h3 (by simp [w678359, h0])
  haveI : NeZero (w589752 q g S) := ⟨h1⟩
  haveI : NeZero ⌈m⌉₊ := ⟨hm0⟩
  haveI : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g)) := ⟨h1⟩
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => h1 (by simp [w589752, h0, zero_pow (show 2 * g ≠ 0 by have := hr.w762454; omega)])))
  have hm1 : (1 : ℝ) ≤ (⌈m⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have w193317 : ((w589752 q g S : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) := by simp [w589752]
  have w560366 : ((w678359 q g S m : ℕ) : ℝ) = (w589752 q g S : ℝ) * ⌈m⌉₊ * ⌈m⌉₊ := by simp [w678359]
  have w256195 : (q : ℝ) ≤ w589752 q g S := by rw [w193317]; nlinarith
  have w236982 : (w589752 q g S : ℝ) ≤ w678359 q g S m := by
    rw [w560366]; have : (0 : ℝ) ≤ w589752 q g S := Nat.cast_nonneg _; nlinarith [mul_le_mul hm1 hm1 zero_le_one (by linarith)]
  have w844866 := hr.w493516 P₀ hP₀
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by rw [w296089]; exact_mod_cast w110546
  have w082945 : Real.log (w678359 q g S m) ≤ S := by
    have : 0 ≤ Real.log (w678359 q g S m) := Real.log_nonneg (by linarith)
    nlinarith
  have w868462 : (Fintype.card w.D : ℝ) * Real.log (w589752 q g S) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) w236982) (by linarith)) w844866
  have w864776 : 4 * S ^ 20 ≤ S ^ 80 := by
    have : (4 : ℝ) ≤ S ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w088852 60)
    have w739633 : 0 ≤ S ^ 20 := by positivity
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := mul_le_mul_of_nonneg_right this w739633
      _ = S ^ 80 := by ring
  have w923365 : w524132 sc.ω S sc.n (w589752 q g S) := fun P hP => le_trans (hr.w641148 P hP) w256195
  have w108523 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ w678359 q g S m := by
    intro P hP
    have w773064 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have := hr.w641148 P hP
    calc 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 = ((P : ℕ) : ℝ) ^ sc.n * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * S ^ 80 := mul_le_mul_of_nonneg_left w864776 w773064
      _ ≤ q := this
      _ ≤ w589752 q g S := w256195
      _ ≤ w678359 q g S m := w236982
  have w589469 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have w435962 : ((w226739 N n M : ℝ≥0) : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have w252251 : 0 < w226739 N n M := by
    have : (0 : ℝ) < (w226739 N n M : ℝ) := by rw [w435962]; exact Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast this
  have w354466 : w226739 N n M ≤ 1 := by
    have : (w226739 N n M : ℝ) ≤ 1 := by
      rw [w435962]; exact Real.rpow_le_one_of_one_le_of_nonpos w589469 (by norm_num)
    exact_mod_cast this
  have w958209 : (w226739 N n M : ℝ)⁻¹ ≤ ((N * n * M : ℕ) : ℝ) := by
    rw [w435962, ← Real.rpow_neg (by linarith), neg_neg]
    calc ((N * n * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w589469 (by norm_num)
      _ = _ := Real.rpow_one _
  have hX : ((N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * (2 ^ g * 2 ^ (g + 1)) ≤ S := by
    have e : ((N * n * M * (v153280 n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) =
        ((N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g := by push_cast; ring
    have := hr.card
    rw [e] at this
    calc _ = ((N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g * 2 ^ (g + 1) := by ring
      _ ≤ S := this
  have hgg : (26 : ℝ) ≤ 2 ^ g * 2 ^ (g + 1) := by
    have a : (2 : ℝ) ^ 10 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr.w762454
    have b : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
    calc (26 : ℝ) ≤ 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ g * 2 ^ (g + 1) := mul_le_mul a b (by norm_num) (by positivity)
  have w966046 : (0 : ℝ) ≤ ((N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have w148603 : ((N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 26 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hgg w966046) hX
  have w356625 : ((N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right w966046 (by norm_num)) w148603
  have w026843 : ((N * n * M : ℕ) : ℝ) ≤ ((N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  have w003307 : ((Fintype.card w.D * (v153280 n * (v153280 n + 1) / 2 + (v153280 n + 1) * n) : ℕ) : ℝ) =
      (w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) := by rw [w296089]; rfl
  have w337308 : (0 : ℝ) ≤ w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n := Nat.cast_nonneg _
  have w599475 : (0 : ℝ) < (w226739 N n M : ℝ) := w252251
  have h2g : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have w590956 : (0 : ℝ) ≤ 3 * g / S := by positivity
  have w325738 := mul_nonneg w337308 (add_nonneg w076847 w828293)
  have w027846 : 0 ≤ w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S := by unfold w194418; linarith
  have w467043 : w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.2 h2g) (add_nonneg w027846 w590956)]
  have w555781 : 0 ≤ Real.log (2 * h * S ^ 5 / (w226739 N n M : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ w599475]
    have w383785 : (1 : ℝ) ≤ S ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul w420040 w383785 zero_le_one (by linarith)
    have w049601 : (w226739 N n M : ℝ) ≤ 1 := by exact_mod_cast w354466
    linarith
  have hsq : (ν + 3 * ((w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (w673289 + 1 / S) + 1 / S + 1 / S) + 2) ^ 2 ≤
      (ν + 3 * w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S + 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold w194418; linarith) 2
  have w548290 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq
    (div_nonneg w767044.le w599475.le)) (le_refl (S ^ 5 * Real.log (2 * h * S ^ 5 / (w226739 N n M : ℝ))))) w800889
  have w801130 : 0 ≤ w915061 w₀ ϖ * (h / (w226739 N n M : ℝ) * (ν + 3 * w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S + 2) ^ 2 +
      S ^ 5 * Real.log (2 * h * S ^ 5 / (w226739 N n M : ℝ))) :=
    mul_nonneg w800889 (add_nonneg (mul_nonneg (div_nonneg w767044.le w599475.le) (sq_nonneg _))
      (mul_nonneg (by positivity) w555781))
  have w440743 : 0 ≤ S ^ 31 := by positivity
  have w259586 : 0 ≤ S ^ 40 := by positivity
  have w117879 : 0 ≤ (g : ℝ) * S ^ 46 := by positivity
  have w546588 := w489823
  unfold w761646 at w546588
  have hfe : (w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (w673289 + 1 / S) + 1 / S + 3 / S ≤ 1 := by
    have := w467043; unfold w194418 at this
    have h3 : (3 : ℝ) / S = 1 / S + 1 / S + 1 / S := by ring
    linarith
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 (by rw [w296089]; exact w110546)
  have hQ := w394665.w154266 (w := w.v886128) (k := n) (r := v153280 n) (D := w.D) (q := w678359 q g S m)
    hr.reg.1 hr.ST hr.w560378 hr.w934701 hN hM hn rfl f hr.w247121 (by rw [w296089]; exact w148603) w082945 w108523 w435962
    sc' w399353 hn' hT' w681963 hτ' w582426 w076847 w684548 w655617 w706581 (by rw [w003307]; linarith)
    (by rw [w003307]; unfold w194418 at w467043; linarith) w852486 w713276
  have hF := w394665.v761929 w₀ hr.gen hr.conj hr.node w hr.host hr.reg (k := n) (r := v153280 n) f h η w252251 w354466
    (fun P hP => by rw [← w772902, ← w916902]; exact hr.w425097 P hP)
    (by have := w356625; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast at this ⊢; linarith)
    hr.w247121 hr.hS hr.hG (q₁ := w589752 q g S) (m := ⌈m⌉₊)
    (by rw [← w916902]; exact hr.w403858.1.trans (Nat.le_ceil m)) (hr.w403858.2.trans (Nat.le_ceil m)) w923365
    (by have := w844866; rw [w560366] at this; exact_mod_cast this)
    (by rw [w003307]; linarith [mul_nonneg w337308 (mul_nonneg w599475.le w655617), pow_nonneg hS0.le 30]) (by rw [w003307]; linarith) hν
    (by rw [w003307]; exact hfe) (by rw [w003307, ← w772902]; exact le_trans (add_le_add (add_le_add le_rfl w548290) le_rfl) (le_trans (le_add_of_nonneg_right w117879) w546588)) w671714 hQ τ
  rw [w003307, ← w772902, show (w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (w673289 + 1 / S) + 1 / S + 3 / S =
      w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S by unfold w194418; ring] at hF
  have hcard0 : (0 : ℝ) < (w924283 N n M g : ℝ) + w178955 N n M g := by
    have h0 : 0 < w924283 N n M g + w178955 N n M g := by
      have := Fintype.card_pos_iff.2 ⟨(w676437 N n M g) ((⟨⟨0, hN⟩, ⟨0, hn⟩, ⟨0, hM⟩⟩, 0), ⟨0, by positivity⟩)⟩
      simpa [Fintype.card_sum] using this
    exact_mod_cast h0
  unfold w089674
  intro X hX
  have hfin : ((Fintype.card (Fin (w924283 N n M g) ⊕ Fin (w178955 N n M g)) : ℕ) : ℝ) =
      w924283 N n M g + w178955 N n M g := by simp [Fintype.card_sum]
  rw [hfin, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hcard0)]
  refine w883580.Field.v690086.w178017.v090508.mono (h := w394665.v651521 (k := n) (r := v153280 n) hr.reg hr.w926837 hr.ST hr.w560378 hr.w934701 hN hM hn rfl hr.w332101 hr.card f hr.w247121
    w252251 w354466 (w958209.trans (w026843.trans w356625)) hr.w641148
    (by have := w868462; rw [w193317] at this; exact_mod_cast this) w027846 he (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (by unfold w761646; linarith) (by positivity)) w133543) τ hF (w676437 N n M g) J
    (Real.sqrt_nonneg _) (fun P hP => ?_) X hX) (hR := le_rfl) (hB := ?_) (he := le_rfl)
  · rw [Real.sq_sqrt (by positivity), ← Equiv.sum_comp ((w676437 N n M g).prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact w394665.w077205 (k := n) (r := v153280 n) f w147720 hβ₀ w767044 w458178 rfl hn (by positivity)
      (by exact_mod_cast hr.w963530) (P : ℕ) sc.n w312268 τ
      (fun y τ' => w189047.w321324 (w189047.w225257 (w920300.w154273 L (w606557 f g) (w747806 f g η x) τ ((w676437 N n M g) y) τ')) h η)
      (fun y hy => by simp only [w588915 y hy, w920300.w154273, ↓reduceIte]; unfold w606557 w826752; simp)
      (fun y τ' hy w713276 => by simp [w588915 y hy, w920300.w154273, w713276])
      (fun y τ' hy => by rw [w297195 (η := η) f w767044, hnx]; simp [w318999 y hy, w920300.w154273, w747806])
  · unfold w106401
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold w761646; linarith) (by positivity))
      w599475.le

end w920300.v493898
