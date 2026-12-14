module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504.w867425
open Finset Real NumberField
open scoped Pointwise Classical

variable {K : Type} [Field K]

def w936198 (w : InfinitePlace K) (B : Finset K) : Finset ℂ := B.image w.embedding

def w619596 (B : Finset K) : ℂ → ℝ := fun _ => 1 / #B

def w730375 (w : InfinitePlace K) (A C : Finset K) : Finset ℂ :=
  (A ×ˢ C).image fun p => w.embedding (p.1 * p.2)

def w922090 (w : InfinitePlace K) (A C : Finset K) : ℂ → ℝ := fun y =>
  (#((A ×ˢ C).filter fun p => w.embedding (p.1 * p.2) = y) : ℝ) / (#A * #C)

def w580362 (θ : ℝ) (A B C : Finset K) (w : InfinitePlace K) (a b c : K) : Set ℤ :=
  Set.image2 (· - ·) (w545850 (w730375 w A C) (w922090 w A C) θ (w.embedding (a * c)))
    (w545850 (w936198 w B) (w619596 B) θ (w.embedding b))

def w847675 (θ : ℝ) (A B C : Finset K) (a b c : K) : Prop :=
  ∀ w : InfinitePlace K, ⌊Real.logb 2 (w c)⌋ ∈ w580362 θ A B C w a b c

theorem w014217 (d : ℝ) : {l : ℤ | (2 : ℝ) ^ l < d ∧ d ≤ (2 : ℝ) ^ (l + 5)}.Finite := by
  rcases le_or_gt d 0 with hd | hd
  · convert Set.finite_empty
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    exact absurd (h.trans_le hd) (not_lt.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) l).le)
  · obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hd (by norm_num : (1 : ℝ) < 2)
    refine (Set.finite_Icc (n - 4) n).subset ?_
    rintro l ⟨h1, h2⟩
    have a1 : l < n + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_le hn2)
    have a2 : n < l + 5 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hn1.trans_le h2)
    exact ⟨by omega, by omega⟩

theorem w097860 (X : Finset ℂ) (ν : ℂ → ℝ) {θ : ℝ} (hθ : 0 < θ) {x : ℂ} (hx : x ∈ X)
    (hν : ∀ y ∈ X, 0 < ν y) : (w545850 X ν θ x).Finite := by
  refine (X.finite_toSet.biUnion fun y _ => w014217 ‖y - x‖).subset ?_
  intro l hl
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
  by_contra h
  simp only [not_exists, not_and] at h
  have heq : X.filter (fun y => ‖y - x‖ ≤ (2 : ℝ) ^ l) = X.filter (fun y => ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5)) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h1⟩
      exact ⟨hy, h1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · rintro ⟨hy, h1⟩
      exact ⟨hy, not_lt.1 fun h2 => h y hy ⟨h2, h1⟩⟩
  have hpos : 0 < ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y :=
    Finset.sum_pos (fun y hy => hν y (Finset.mem_filter.1 hy).1)
      ⟨x, Finset.mem_filter.2 ⟨hx, by rw [sub_self, norm_zero]; positivity⟩⟩
  have hl' : ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤
      (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y := hl
  rw [heq] at hl'
  nlinarith [mul_pos hθ hpos]

theorem w891418 {w : InfinitePlace K} {B : Finset K} {N : ℕ} (hBN : #B ≤ N) :
    ∀ y ∈ w936198 w B, 1 / (N : ℝ) ≤ w619596 B y := by
  intro y hy
  obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hy
  have : (0 : ℝ) < #B := by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩
  exact one_div_le_one_div_of_le this (by exact_mod_cast hBN)

theorem w461288 (w : InfinitePlace K) (B : Finset K) : ∑ y ∈ w936198 w B, w619596 B y ≤ 1 := by
  simp only [w619596, Finset.sum_const, nsmul_eq_mul, w936198]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · have : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
    rw [mul_one_div, div_le_one this]
    exact_mod_cast Finset.card_image_le

theorem w980334 {w : InfinitePlace K} {A C : Finset K} {N : ℕ} (hAN : #A ≤ N) (w226095 : #C ≤ N) :
    ∀ y ∈ w730375 w A C, 1 / (N : ℝ) ^ 2 ≤ w922090 w A C y := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
  have h1 : 1 ≤ #((A ×ˢ C).filter fun q => w.embedding (q.1 * q.2) = w.embedding (p.1 * p.2)) :=
    Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  obtain ⟨ha, hc⟩ := Finset.mem_product.1 hp
  have hA : (0 : ℝ) < #A := by exact_mod_cast Finset.card_pos.2 ⟨_, ha⟩
  have hC : (0 : ℝ) < #C := by exact_mod_cast Finset.card_pos.2 ⟨_, hc⟩
  have hAC : (#A : ℝ) * #C ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by exact_mod_cast hAN) (by exact_mod_cast w226095) hC.le (by positivity)
  calc 1 / (N : ℝ) ^ 2 ≤ 1 / (#A * #C) := one_div_le_one_div_of_le (by positivity) hAC
    _ ≤ w922090 w A C (w.embedding (p.1 * p.2)) := by
      unfold w922090
      gcongr
      exact_mod_cast h1

theorem w682240 (w : InfinitePlace K) (A C : Finset K) :
    ∑ y ∈ w730375 w A C, w922090 w A C y ≤ 1 := by
  unfold w922090 w730375
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h := Finset.card_eq_sum_card_image (fun p : K × K => w.embedding (p.1 * p.2)) (A ×ˢ C)
  rw [← h, Finset.card_product, Nat.cast_mul]
  exact div_self_le_one _

theorem w767118 (hD : w020182) (θ : ℝ) (hθ : 0 < θ) (w425588 : θ < 1 / 4)
    (A B C : Finset K) (N : ℕ) (hAN : #A ≤ N) (hBN : #B ≤ N) (w226095 : #C ≤ N) (w : InfinitePlace K)
    {a b c : K} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    (w580362 θ A B C w a b c).Finite ∧
      ((w580362 θ A B C w a b c).ncard : ℝ) ≤ 50 * Real.log N ^ 2 / θ ^ 2 := by
  have hN : 1 ≤ N := (Finset.card_pos.2 ⟨a, ha⟩).trans_le hAN
  have w595136 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2, -⟩ := hD θ N (w936198 w B) (w730375 w A C) (w619596 B) (w922090 w A C) hθ w425588 hN
    (w891418 hBN) (w980334 hAN w226095) (w461288 w B) (w682240 w A C)
  have hx1 : w.embedding b ∈ w936198 w B := Finset.mem_image_of_mem _ hb
  have hx2 : w.embedding (a * c) ∈ w730375 w A C :=
    Finset.mem_image.2 ⟨(a, c), Finset.mem_product.2 ⟨ha, hc⟩, rfl⟩
  have w986481 : ∀ y ∈ w936198 w B, 0 < w619596 B y := fun y hy =>
    lt_of_lt_of_le (by positivity) (w891418 hBN y hy)
  have w056908 : ∀ y ∈ w730375 w A C, 0 < w922090 w A C y := fun y hy =>
    lt_of_lt_of_le (by positivity) (w980334 hAN w226095 y hy)
  have w392273 := w097860 _ _ hθ hx2 w056908
  have w203289 := w097860 _ _ hθ hx1 w986481
  have w463900 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  refine ⟨w392273.image2 _ w203289, ?_⟩
  have hcard : (w580362 θ A B C w a b c).ncard ≤
      (w545850 (w730375 w A C) (w922090 w A C) θ (w.embedding (a * c))).ncard *
        (w545850 (w936198 w B) (w619596 B) θ (w.embedding b)).ncard := by
    unfold w580362
    rw [← Set.image_uncurry_prod, ← Set.ncard_prod]
    exact Set.ncard_image_le (w392273.prod w203289)
  calc ((w580362 θ A B C w a b c).ncard : ℝ)
      ≤ ((w545850 (w730375 w A C) (w922090 w A C) θ (w.embedding (a * c))).ncard : ℝ) *
        (w545850 (w936198 w B) (w619596 B) θ (w.embedding b)).ncard := by exact_mod_cast hcard
    _ ≤ (10 * Real.log N / θ) * (5 * Real.log N / θ) :=
      mul_le_mul (h2 _ hx2) (h1 _ hx1) (by positivity) (by positivity)
    _ = 50 * Real.log N ^ 2 / θ ^ 2 := by field_simp; ring

theorem w693795 {Ω : Type} (s : Finset Ω) (E : Ω → Prop) :
    (w403676.v656763 s).w987722 E = (#(s.filter E) : ℝ) / #s := by
  simp [w403676.w987722, w403676.v656763, Finset.sum_const, div_eq_mul_inv]

theorem w703425 {α : Type} (A B C : Finset α) (Q : α → α → α → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => Q ω.1 ω.2.1 ω.2.2) =
      ∑ c ∈ C, #((A ×ˢ B).filter fun p => Q p.1 p.2 c) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ω : α × α × α => ω.2.2) (t := C)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    refine Finset.card_nbij' (fun ω => (ω.1, ω.2.1)) (fun p => (p.1, p.2, c)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c'⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
      obtain ⟨⟨⟨ha, hb, -⟩, hQ⟩, rfl⟩ := h
      exact ⟨⟨ha, hb⟩, hQ⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1, h.1.2, hc⟩, h.2⟩, trivial⟩
    · rintro ⟨a, b, c'⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · rintro ⟨a, b⟩ -
      rfl
  · intro ω hω
    exact (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_filter.1 hω).1).2).2

theorem w732853 (hD : w020182) {θ : ℝ} (hθ : 0 < θ) (w425588 : θ < 1 / 4) (A B C : Finset K) {N : ℕ}
    (hN : 1 ≤ N) (hAN : #A ≤ N) (hBN : #B ≤ N) (w226095 : #C ≤ N) (w : InfinitePlace K) {c : K} (hc : c ∈ C)
    (hc0 : c ≠ 0) (s : K) :
    (#((A ×ˢ B).filter fun p => p.1 + p.2 = s ∧ ⌊Real.logb 2 (w c)⌋ ∉ w580362 θ A B C w p.1 p.2 c) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ))) := by
  obtain ⟨-, -, h3⟩ := hD θ N (w936198 w B) (w730375 w A C) (w619596 B) (w922090 w A C) hθ w425588 hN
    (w891418 hBN) (w980334 hAN w226095) (w461288 w B) (w682240 w A C)
  refine le_trans ?_ (h3 (w.embedding s) (w.embedding c) ((map_ne_zero _).2 hc0))
  have hsub : ∀ p : K × K, p.1 + p.2 = s → w.embedding s - w.embedding p.1 = w.embedding p.2 := by
    intro p hp; rw [← hp, map_add]; ring
  exact_mod_cast Finset.card_le_card_of_injOn (fun p : K × K => w.embedding p.1) (fun (p : K × K) hp => by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨ha, hb⟩, hs, w373821⟩ := hp
    refine ⟨Finset.mem_image.2 ⟨w.embedding p.2, Finset.mem_image_of_mem _ hb, ?_⟩, ?_, ?_⟩
    · rw [← hs, map_add]; ring
    · exact Finset.mem_image.2 ⟨(p.1, c), Finset.mem_product.2 ⟨ha, hc⟩, map_mul _ _ _⟩
    · rw [InfinitePlace.norm_embedding_eq, ← map_mul w.embedding, hsub p hs]
      exact w373821)
    (fun (p : K × K) hp (q : K × K) hq hpq => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      have h1 : p.1 = q.1 := w.embedding.injective hpq
      have h2 : p.2 = q.2 := by
        have := hp.2.1.trans hq.2.1.symm
        rw [h1] at this
        exact add_left_cancel this
      exact Prod.ext h1 h2)

theorem w962963 [NumberField K] (hD : w020182) (η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) (w425588 : θ < 1 / 4)
    (A B C : Finset K) (N : ℕ) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (w819175 : (0 : K) ∉ C)
    (hAN : #A ≤ N) (hBN : #B ≤ N) (w226095 : #C ≤ N) (hsum : (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η))
    (w003476 : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ (N : ℝ) ^ (η / 4)) :
    (w403676.v656763 (A ×ˢ B ×ˢ C)).w987722 (fun ω => ¬ w847675 θ A B C ω.1 ω.2.1 ω.2.2) ≤
      (Fintype.card (InfinitePlace K) + 1) * (N : ℝ) ^ (-(η / 4)) := by
  have hN : 1 ≤ N := (Finset.card_pos.2 hA).trans_le hAN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w143865 : (0 : ℝ) < N := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (N : ℝ) ^ (η / 4) := ⟨_, rfl⟩
  have w146387 : 1 ≤ Q := hQ ▸ Real.one_le_rpow hn (by positivity)
  have w307765 : 0 < Q := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Q * Q := ⟨_, rfl⟩
  have w404670 : 0 < T := hT ▸ mul_pos w307765 w307765
  have w414016 : (N : ℝ) ^ η = T * T := by
    rw [hT, hQ, ← Real.rpow_add w143865, ← Real.rpow_add w143865]; ring_nf
  have w548040 : (N : ℝ) ^ (-η) = (T * T)⁻¹ := by rw [Real.rpow_neg w143865.le, w414016]
  have w737980 : (N : ℝ) ^ (-(η / 4)) = Q⁻¹ := by rw [Real.rpow_neg w143865.le, hQ]
  have hD' : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ Q := hQ ▸ w003476
  obtain ⟨R, hR⟩ : ∃ R : K → ℕ, R = fun s => #((A ×ˢ B).filter fun p => p.1 + p.2 = s) := ⟨_, rfl⟩
  have w740289 : (#((A ×ˢ B).filter fun p => (R (p.1 + p.2) : ℝ) ≤ T) : ℝ) ≤ #A * #B * T⁻¹ := by
    set P := (A ×ˢ B).filter fun p => (R (p.1 + p.2) : ℝ) ≤ T with hP
    have h := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) P
    have h1 : (#P : ℝ) ≤ #(P.image fun p : K × K => p.1 + p.2) * T := by
      rw [h, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      refine le_trans ?_ (Finset.mem_filter.1 hp).2
      rw [hR]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have h2 : #(P.image fun p : K × K => p.1 + p.2) ≤ #(A + B) := by
      refine Finset.card_le_card fun s hs => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
      exact Finset.add_mem_add this.1 this.2
    calc (#P : ℝ) ≤ #(A + B) * T := h1.trans (by gcongr)
      _ ≤ #A * #B * (T * T)⁻¹ * T := by rw [← w548040]; exact mul_le_mul_of_nonneg_right hsum w404670.le
      _ = #A * #B * T⁻¹ := by field_simp
  have w657095 : ∀ c ∈ C, ∀ w : InfinitePlace K,
      (#((A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
        ⌊Real.logb 2 (w c)⌋ ∉ w580362 θ A B C w p.1 p.2 c) : ℝ) ≤ #A * #B * Q⁻¹ := by
    intro c hc w
    have hc0 : c ≠ 0 := fun h => w819175 (h ▸ hc)
    set L := (A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
      ⌊Real.logb 2 (w c)⌋ ∉ w580362 θ A B C w p.1 p.2 c with hL
    have h := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) L
    have w220495 : ∀ s ∈ L.image (fun p : K × K => p.1 + p.2),
        (#(L.filter fun p => p.1 + p.2 = s) : ℝ) ≤ R s * Q⁻¹ := by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have hTR : T < R (p.1 + p.2) := (Finset.mem_filter.1 hp).2.1
      have hsub : L.filter (fun q => q.1 + q.2 = p.1 + p.2) ⊆ (A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2 ∧
          ⌊Real.logb 2 (w c)⌋ ∉ w580362 θ A B C w q.1 q.2 c := by
        intro q hq
        simp only [hL, Finset.mem_filter] at hq ⊢
        exact ⟨hq.1.1, hq.2, hq.1.2.2⟩
      calc (#(L.filter fun q => q.1 + q.2 = p.1 + p.2) : ℝ) ≤ Q :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub)
              ((w732853 hD hθ w425588 A B C hN hAN hBN w226095 w hc hc0 _).trans hD')
        _ ≤ R (p.1 + p.2) * Q⁻¹ := by
            rw [le_mul_inv_iff₀ w307765, ← hT]; exact hTR.le
    have w591984 : ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ) ≤ #A * #B := by
      have h2 := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) (A ×ˢ B)
      calc ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ)
          ≤ ∑ s ∈ (A ×ˢ B).image (fun p : K × K => p.1 + p.2), (R s : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.filter_subset _ _))
              (fun _ _ _ => by positivity)
        _ = #A * #B := by rw [← Nat.cast_mul, ← Finset.card_product, h2, Nat.cast_sum, hR]
    calc (#L : ℝ) = ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (#(L.filter fun p => p.1 + p.2 = s) : ℝ) := by
          rw [h, Nat.cast_sum]
      _ ≤ ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ) * Q⁻¹ := Finset.sum_le_sum w220495
      _ = (∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ)) * Q⁻¹ := by rw [Finset.sum_mul]
      _ ≤ #A * #B * Q⁻¹ := by gcongr
  have w286148 : ∀ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ w847675 θ A B C p.1 p.2 c) : ℝ) ≤
      #A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹) := by
    intro c hc
    have hsub : (A ×ˢ B).filter (fun p => ¬ w847675 θ A B C p.1 p.2 c) ⊆
        (A ×ˢ B).filter (fun p => (R (p.1 + p.2) : ℝ) ≤ T) ∪ Finset.univ.biUnion fun w : InfinitePlace K =>
          (A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
            ⌊Real.logb 2 (w c)⌋ ∉ w580362 θ A B C w p.1 p.2 c := by
      intro p hp
      obtain ⟨w066011, w373821⟩ := Finset.mem_filter.1 hp
      unfold w847675 at w373821
      simp only [not_forall] at w373821
      obtain ⟨w, hw⟩ := w373821
      rcases le_or_gt (R (p.1 + p.2) : ℝ) T with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨w066011, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨w066011, h, hw⟩⟩)
    calc (#((A ×ˢ B).filter fun p => ¬ w847675 θ A B C p.1 p.2 c) : ℝ)
        ≤ #((A ×ˢ B).filter (fun p => (R (p.1 + p.2) : ℝ) ≤ T)) + ∑ w : InfinitePlace K,
            (#((A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
              ⌊Real.logb 2 (w c)⌋ ∉ w580362 θ A B C w p.1 p.2 c) : ℝ) := by
          have := (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le))
          exact_mod_cast this
      _ ≤ #A * #B * T⁻¹ + ∑ _w : InfinitePlace K, #A * #B * Q⁻¹ :=
          add_le_add w740289 (Finset.sum_le_sum fun w _ => w657095 c hc w)
      _ = #A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w725415 := w703425 A B C (fun a b c => ¬ w847675 θ A B C a b c)
  have w446516 : (∑ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ w847675 θ A B C p.1 p.2 c) : ℝ)) ≤
      #C * (#A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum w286148
  have w082438 : T⁻¹ ≤ Q⁻¹ := by rw [hT]; exact inv_anti₀ w307765 (le_mul_of_one_le_right w307765.le w146387)
  have hA' : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hB' : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hC' : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  rw [w693795, w725415, Finset.card_product, Finset.card_product, w737980, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_mul, div_le_iff₀ (by positivity)]
  calc _ = (∑ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ w847675 θ A B C p.1 p.2 c) : ℝ)) := by congr!
    _ ≤ #C * (#A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹)) := w446516
    _ = (#A * (#B * #C)) * T⁻¹ + Fintype.card (InfinitePlace K) * Q⁻¹ * (#A * (#B * #C)) := by ring
    _ ≤ (#A * (#B * #C)) * Q⁻¹ + Fintype.card (InfinitePlace K) * Q⁻¹ * (#A * (#B * #C)) := by gcongr
    _ = (Fintype.card (InfinitePlace K) + 1) * Q⁻¹ * (#A * (#B * #C)) := by ring

end w387988.w898504.w867425
