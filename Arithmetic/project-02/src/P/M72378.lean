import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208

open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem w759084 {S : Set R} {k M M' : ℕ} {y : R⸨X⸩} (h : w799828 S k M y) (hM : M' ≤ M) :
    w799828 S k M' y :=
  fun w hw => h w (hw.trans hM)

private theorem w442940 {S : Set R} {k M : ℕ} {y : R⸨X⸩} (h : v804745 S y) : w799828 S k M y :=
  fun _ _ => h _

private theorem w022377 (S : Subring R) (n : ℤ) : v804745 (S : Set R) (single n (1 : R)) := by
  intro m
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem w018562 {S : Subring R} {g n : ℕ} (hS : IsUnit (small g : S)) (hn : 0 < n)
    (hn' : n ≤ (4 * g + 2) ^ 4) : IsUnit (n : S) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn hn')) hS

private theorem w491739 (g : ℕ) : 4 * g + 1 ≤ (4 * g + 2) ^ 4 :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)

private theorem w180581 (hrel : v425403) (w286148 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : w569116 R g} (hC : C.v225906) {a b : ℕ} {y z : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : IsUnit (a : S)) (hy : w371391 a y) (hz : w371391 b z) (w567796 : y ∈ C.ring) (hzC : z ∈ C.ring)
    (hyS : v804745 (S : Set R) y) (w055033 : w799828 (S : Set R) b (a * b) z) : v804745 (S : Set R) z := by
  obtain ⟨F, hF⟩ := (hrel R a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC w567796 hzC
  have w639332 := (hrel R a b y z ha hb hab hy hz).2.1 F S hF (w442940 hyS) w055033
  exact w286148 R S a b y z F ha hu hy hz hF w639332 hyS

private theorem w934807 (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem v524605.w694196 (hrel : v425403) (w286148 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : w569116 R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.v225906) {y : ℕ → R⸨X⸩}
    (hy : v524605 g C.ring y)
    (hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w799828 (S : Set R) j ((4 * g + 2) ^ 2) (y j)) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), v804745 (S : Set R) (y j) := by
  have key : ∀ k, k ≤ 2 * g + 1 → v804745 (S : Set R) (y (2 * g + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hy.1]
      exact w022377 S _
    | succ k ih =>
      intro hk
      have hA := hy.2 (2 * g + k) ⟨by omega, by omega⟩
      have hB := hy.2 (2 * g + (k + 1)) ⟨by omega, by omega⟩
      have hunit : IsUnit ((2 * g + k : ℕ) : S) :=
        w018562 hS (by omega) ((show 2 * g + k ≤ 4 * g + 1 by omega).trans (w491739 g))
      refine w180581 hrel w286148 hC (by omega) (by omega) ?_ hunit hA.2 hB.2 hA.1 hB.1 (ih (by omega)) ?_
      · rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
        exact w934807 _
      · refine w759084 (hyS (2 * g + (k + 1)) ⟨by omega, by omega⟩) ?_
        have h1 : 2 * g + k ≤ 4 * g + 2 := by omega
        have h2 : 2 * g + (k + 1) ≤ 4 * g + 2 := by omega
        calc (2 * g + k) * (2 * g + (k + 1)) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul h1 h2
          _ = (4 * g + 2) ^ 2 := (sq _).symm
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
  exact key k (by omega)

private theorem v524605.w756584 (hrel : v425403) (w286148 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : w569116 R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.v225906) {y : ℕ → R⸨X⸩}
    (hy : v524605 g C.ring y) (w072924 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), v804745 (S : Set R) (y j))
    {h : R⸨X⸩} (hh : h ∈ C.ring) (h0 : ∀ n < -(2 * g : ℤ), h.coeff n = 0)
    (hW : w799828 (S : Set R) (2 * g) (2 * g * (2 * g + 1)) h) : v804745 (S : Set R) h := by
  have hA := hy.2 (2 * g) ⟨le_rfl, by omega⟩
  have hB := hy.2 (2 * g + 1) ⟨by omega, by omega⟩
  have w310462 := w072924 (2 * g + 1) ⟨by omega, by omega⟩
  have hz : w371391 (2 * g + 1) (y (2 * g + 1) + h) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add, hB.2.1, h0 _ (by push_cast; omega), add_zero]
    · rw [HahnSeries.coeff_add, hB.2.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
  have w055033 : w799828 (S : Set R) (2 * g + 1) (2 * g * (2 * g + 1)) (y (2 * g + 1) + h) := by
    intro w hw
    rw [HahnSeries.coeff_add]
    refine S.add_mem (w310462 _) ?_
    rcases w with _ | w
    · rw [h0 _ (by push_cast; omega)]
      exact S.zero_mem
    · have hw' := hW w (by omega)
      have e : ((w + 1 : ℕ) : ℤ) - ((2 * g + 1 : ℕ) : ℤ) = (w : ℤ) - ((2 * g : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e]
      exact hw'
  have hunit : IsUnit ((2 * g : ℕ) : S) :=
    w018562 hS (by omega) ((show 2 * g ≤ 4 * g + 1 by omega).trans (w491739 g))
  have w925840 := w180581 hrel w286148 hC (by omega) (by omega) (w934807 _) hunit hA.2 hz hA.1
    (C.ring.add_mem hB.1 hh) (w072924 _ ⟨le_rfl, by omega⟩) w055033
  intro n
  have e : h.coeff n = (y (2 * g + 1) + h).coeff n - (y (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]
    ring
  rw [e]
  exact S.sub_mem (w925840 n) (w310462 n)

private theorem w624084 {g : ℕ} {C : w569116 R g} (hC : C.v225906) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.w658876
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.w658876 := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.w730648 l hlg k hk]
    split_ifs with h
    · omega
    · rfl

private theorem w886850 (hbl : w589792) {S : Subring R} {g : ℕ} {C : w569116 R g} (hg : 0 < g)
    (hC : C.v225906)
    (hN : C.v645707) (w800715 : ∀ j ≤ 4 * g + 1, v804745 (S : Set R) (C.f j)) : ∀ j, v804745 (S : Set R) (C.f j) := by
  obtain ⟨hsum, w295639, -⟩ := hbl R g C hC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact w800715 j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 * g := ⟨j - 2 * g, by omega⟩
  have w940972 : m + 2 * g ∉ C.w658876 := fun h => by have := (hC.range _ h).2; omega
  have w209920 : v804745 (S : Set R) (C.f m) := ih m (by omega)
  have w728137 : ∀ n, (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m).coeff n = (C.f m).coeff (n + 2 * g) := by
    intro n
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    push_cast
    ring
  have w595835 : v804745 (S : Set R) (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m) := fun n => by
    rw [w728137]
    exact w209920 _
  set d := C.f (m + 2 * g) - single (-(2 * g : ℕ) : ℤ) 1 * C.f m with hd
  have w385885 : d ∈ C.ring := by
    rw [hd, ← hN.1]
    exact C.ring.sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
      (C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  have w220495 : ∀ l : ℕ, v804745 (S : Set R) (d.coeff (-(l : ℤ)) • C.f l) := by
    intro l n
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hlg : l ∈ C.w658876
    · rw [hC.zero l hlg, HahnSeries.coeff_zero, mul_zero]
      exact S.zero_mem
    rcases lt_or_ge l (m + 2 * g) with hl | hl
    · refine S.mul_mem ?_ (ih l hl n)
      rw [hd, HahnSeries.coeff_sub, hC.w730648 _ w940972 l hlg]
      refine S.sub_mem ?_ (w595835 _)
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · have hm : w371391 m (C.f m) := w295639 m (by omega)
      have hj' : w371391 (m + 2 * g) (C.f (m + 2 * g)) := w295639 _ (by omega)
      have w579418 : d.coeff (-(l : ℤ)) = 0 := by
        rw [hd, HahnSeries.coeff_sub, w728137]
        rcases hl.lt_or_eq with hl | rfl
        · rw [hj'.2 _ (by push_cast; omega), hm.2 _ (by omega), sub_zero]
        · rw [hj'.1, show -(((m + 2 * g : ℕ)) : ℤ) + 2 * g = -(m : ℤ) by push_cast; ring, hm.1, sub_self]
      rw [w579418, zero_mul]
      exact S.zero_mem
  have w163277 : v804745 (S : Set R) d := by
    rw [(hsum d).mp w385885]
    refine finsum_induction (fun x => v804745 (S : Set R) x) (fun n => ?_) (fun x y hx hy n => ?_) w220495
    · rw [HahnSeries.coeff_zero]
      exact S.zero_mem
    · rw [HahnSeries.coeff_add]
      exact S.add_mem (hx n) (hy n)
  intro n
  rw [← sub_add_cancel (C.f (m + 2 * g)) (single (-(2 * g : ℕ) : ℤ) 1 * C.f m), ← hd, HahnSeries.coeff_add]
  exact S.add_mem (w163277 n) (w595835 n)

theorem w285902 : w635516 := by
  intro hbl hrel w286148 R _ _ S g C hg hS hC
  refine ⟨fun y hy hyS => ⟨v524605.w694196 hrel w286148 hg hS hC hy hyS, fun h hh h0 hW =>
    v524605.w756584 hrel w286148 hg hS hC hy (v524605.w694196 hrel w286148 hg hS hC hy hyS) hh h0 hW⟩,
    fun hN w046396 => ?_⟩
  have w295639 := (hbl R g C hC).2.1
  have hy : v524605 g C.ring C.f := ⟨hN.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, w295639 j hj.1⟩⟩
  have hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w799828 (S : Set R) j ((4 * g + 2) ^ 2) (C.f j) := by
    intro j hj w hw
    obtain ⟨hj1, hj2⟩ := hj
    have hp : ((j, (w : ℤ)) : ℕ × ℤ) ∈ w740608 g := by
      simp only [w740608, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, by omega, by exact_mod_cast hw⟩
    exact w046396 _ hp
  have hmid := v524605.w694196 hrel w286148 hg hS hC hy hyS
  have w800715 : ∀ j ≤ 4 * g + 1, v804745 (S : Set R) (C.f j) := by
    intro j hj
    by_cases h2 : 2 * g ≤ j
    · exact hmid j ⟨h2, hj⟩
    refine v524605.w756584 hrel w286148 hg hS hC hy hmid (Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun n hn => w624084 hC (by omega) hn) ?_
    intro w hw
    have hw' : (w : ℤ) ≤ 2 * g * (2 * g + 1) := by exact_mod_cast hw
    have hp : ((j, (w : ℤ) - 2 * g + j) : ℕ × ℤ) ∈ w740608 g := by
      simp only [w740608, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ?_⟩
      have : (j : ℤ) < 2 * g := by exact_mod_cast (not_le.mp h2)
      nlinarith
    have hc := w046396 _ hp
    dsimp only [w569116.c] at hc
    rwa [show (w : ℤ) - 2 * g + j - j = (w : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring] at hc
  intro j w
  exact w886850 hbl hg hC hN w800715 j (w - j)

end w439130.w705092.w541206.v476208
