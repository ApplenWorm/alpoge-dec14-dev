import P.M15797
import P.M81413
import P.M70609
import P.M03785
import P.M92728
import P.M10089

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379
open HahnSeries (single)
open w017126 w572048

variable {R : Type} [CommRing R]

private def w482450 (hF : w411010) (hP : w679426) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R) : w569116 R g :=
  ⟨S, w617960 g (v929462 hF hP g S t x)⟩

private theorem w925519 {R' : Type} [CommRing R'] {g : ℕ} {C : w569116 R g} (hC : C.w184553) (ρ : R →+* R') :
    (C.map ρ).w184553 := by
  obtain ⟨⟨h0, w328243, h2g⟩, hchain, w800715, w539582⟩ := hC
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · show (C.f 0).map ρ = 1
    rw [h0, ← BaseChange.v907323, map_one]
  · show (C.f j).map ρ = 0
    rw [w328243 j hj, ← BaseChange.v907323, map_zero]
  · show (C.f (2 * g)).map ρ = _
    rw [h2g, BaseChange.w611220, map_one]
  · obtain ⟨hm, F, hF⟩ := hchain j hj
    exact ⟨w890256 ρ hm, _, w598414 ρ hF⟩
  · obtain ⟨hm, F, hF⟩ := w800715 h hh
    have e : (C.map ρ).f (2 * g + 1) + (C.map ρ).f h = (C.f (2 * g + 1) + C.f h).map ρ := by
      rw [← BaseChange.v907323, map_add]; rfl
    rw [e]
    exact ⟨w890256 ρ hm, _, w598414 ρ hF⟩
  · show (C.f j).map ρ = (C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ - ∑ l ∈ Finset.range j,
      ((C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ
    rw [w539582 j hj]
    simp only [← BaseChange.v907323, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChange.v907323, BaseChange.v916809, ← map_mul, BaseChange.v907323,
      HahnSeries.map_coeff]
    rfl


private theorem w562247 (hF : w411010) (hP : w679426) {g : ℕ} {S : Finset ℕ} {t : R} (x : ℕ × ℤ → R)
    (hg : 0 < g) (hS : w147810 g S) (ht : small g * t = 1) : (w482450 hF hP g S t x).w184553 := by
  have hf : ∀ j ≤ 4 * g + 1, (w482450 hF hP g S t x).f j = v929462 hF hP g S t x j :=
    fun j hj => w400133 _ hj
  have w112245 : ∀ j, 2 * g ≤ j → j ≤ 4 * g + 1 → (w482450 hF hP g S t x).f j = v113546 hF hP g t x (j - 2 * g) := by
    intro j h1 h2
    have w839087 : j ∉ S := fun h => by have := (hS.2 j h).2; omega
    rw [hf j h2]
    simp [v929462, w839087, show j ≠ 0 by omega, show ¬ j < 2 * g by omega]
  have hm0 : w371391 (2 * g) (v113546 hF hP g t x 0) := by simpa using w608243 hF hP x hg ht (k := 0) (by omega)
  have hm1 : w371391 (2 * g + 1) (v113546 hF hP g t x 1) := w608243 hF hP x hg ht (k := 1) (by omega)
  have hr0 := w855458 hF hP x hg ht (k := 0) (by omega)
  simp only [add_zero, zero_add] at hr0
  have h2g : (w482450 hF hP g S t x).f (2 * g) = v113546 hF hP g t x 0 := by
    rw [w112245 _ le_rfl (by omega), Nat.sub_self]
  have w440167 : (w482450 hF hP g S t x).f (2 * g + 1) = v113546 hF hP g t x 1 := by
    rw [w112245 _ (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · rw [hf 0 (by omega)]; simp [v929462]
  · have hj' : j ∈ S := hj
    have := (hS.2 j hj').1
    rw [hf j (by have := (hS.2 j hj').2; omega)]
    simp [v929462, hj', show j ≠ 0 by omega]
  · rw [h2g]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ 2 * g := by have := hj.2; omega
    rw [w112245 (2 * g + k) (by omega) (by omega), w112245 (2 * g + k + 1) (by omega) (by omega),
      show 2 * g + k - 2 * g = k by omega, show 2 * g + k + 1 - 2 * g = k + 1 by omega]
    exact ⟨w608243 hF hP x hg ht (k := k + 1) (by omega), _, w855458 hF hP x hg ht hk⟩
  · rw [h2g, w440167]
    by_cases h0 : h = 0
    · subst h0
      rw [hf 0 (by omega)]
      simp only [v929462, ite_true]
      refine ⟨w468572 (by omega) hm1, bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] _, ?_, w739395 (by omega) (by omega) hr0.2⟩
      rw [aeval_bind₁]
      have e : (fun i => aeval ![v113546 hF hP g t x 0, v113546 hF hP g t x 1 + 1]
          (![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] i)) = ![v113546 hF hP g t x 0, v113546 hF hP g t x 1] := by
        funext i; fin_cases i <;> simp
      rw [e]; exact hr0.1
    by_cases w351207 : h ∈ S
    · rw [hf h (by omega)]
      simp only [v929462, h0, w351207, ite_true, ite_false, add_zero]
      exact ⟨hm1, _, hr0⟩
    · rw [hf h (by omega)]
      simp only [v929462, h0, w351207, hh, ite_true, ite_false, add_sub_cancel]
      exact ⟨(w118312 hF hP (by omega) (by omega) (w934807 _) (w621145 ht (by omega) (by omega))
        hm0 (w618027 _ _ _)).1, _, (w118312 hF hP (by omega) (by omega) (w934807 _)
        (w621145 ht (by omega) (by omega)) hm0 (w618027 _ _ _)).2⟩
  · show w617960 g (v929462 hF hP g S t x) j = w617960 g (v929462 hF hP g S t x) (2 * g) *
      w617960 g (v929462 hF hP g S t x) (j - 2 * g) - ∑ l ∈ Finset.range j, (w617960 g (v929462 hF hP g S t x)
        (2 * g) * w617960 g (v929462 hF hP g S t x) (j - 2 * g)).coeff (-(l : ℤ)) •
          w617960 g (v929462 hF hP g S t x) l
    rw [w400133 (j := 2 * g) _ (by omega), w357057 _ hg hj]

private theorem w211092 (hF : w411010) (hP : w679426) {R' : Type} [CommRing R'] (ρ : R →+* R')
    {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1)
    (hy : w371391 a y) (hu : w371391 b u) {z' : R'⸨X⸩} {F' : MvPolynomial (Fin 2) R'} (hz' : w371391 b z')
    (hF' : w707149 a b (y.map ρ) z' F')
    (hc : ∀ w : ℕ, 1 ≤ w → w ≤ a * b → z'.coeff ((w : ℤ) - b) = ρ (u.coeff ((w : ℤ) - b))) :
    (w748318 hF hP a b ta y u).map ρ = z' := by
  obtain ⟨w172296, hzr⟩ := w118312 hF hP ha hb hab ht hy hu
  have w726112 := w336281 hF ha hb hab hy hu
  have w508645 : w371391 a (y.map ρ) := w890256 ρ hy
  have h1 : w331596 a b (y.map ρ) z' (MvPolynomial.map ρ (w718767 hF a b y u)) := by
    refine ((hF R a b y u ha hb hab hy hu).2 _ w726112).1 R' ρ (y.map ρ) z' w508645 hz' fun w hw => ⟨by simp, ?_⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw1
    · simp [hz'.1, hu.1]
    · exact hc w hw1 hw
  have h2 : F' = MvPolynomial.map ρ (w718767 hF a b y u) :=
    (hF R' a b (y.map ρ) z' ha hb hab w508645 hz').1.unique (w594154 hF') h1
  have ht' : (a : R') * ρ ta = 1 := by rw [← map_natCast ρ, ← map_mul, ht, map_one]
  exact (hP R' a b (ρ ta) (y.map ρ) _ ha hb ht' w508645 h1.1).1.unique ⟨w890256 ρ w172296, w598414 ρ hzr⟩
    ⟨hz', h2 ▸ hF'⟩

private theorem w369326 {R' : Type} [CommRing R'] {g : ℕ} (C' : w569116 R' g) (w573381 : C'.v225906) {j : ℕ}
    (hj : 4 * g ≤ j) : C'.f j = C'.f (2 * g) * C'.f (j - 2 * g) - ∑ l ∈ Finset.range j,
      (C'.f (2 * g) * C'.f (j - 2 * g)).coeff (-(l : ℤ)) • C'.f l := by
  set P := C'.f (2 * g) * C'.f (j - 2 * g) with hP
  have hmem : P ∈ C'.ring := mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have w295639 : w371391 j P := by
    have := v476208.w438592.w589792.v413340.w558704
      (v476208.w438592.w589792.v413340.w887295 C' w573381 (le_refl (2 * g)))
      (v476208.w438592.w589792.v413340.w887295 C' w573381 (show 2 * g ≤ j - 2 * g by omega))
    rwa [show 2 * g + (j - 2 * g) = j by omega] at this
  have w354342 := (v476208.w438592.w589792.v413340.w761177 C' w573381 P).1 hmem
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), Finset.sum_range_succ, w295639.1, one_smul]
    at w354342
  · linear_combination -w354342 + hP
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlj
    exact hl (by rw [w295639.2 _ (by omega), zero_smul])

private theorem w196416 (hs : v476208.v754175) (hF : w411010) (hP : w679426) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (C' : w569116 R' g) (hd : IsDomain R') (w573381 : C'.v225906) (hn : C'.v645707) (w473837 : C'.w658876 = S)
    (hc : ∀ p ∈ w740608 g, C'.c p.1 p.2 = ρ (x p)) : (w482450 hF hP g S t x).map ρ = C' := by
  have w295639 : ∀ j, 2 * g ≤ j → w371391 j (C'.f j) := fun j hj =>
    v476208.w438592.w589792.v413340.w887295 C' w573381 hj
  have w633072 : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hrel : ∀ a b (y z : R'⸨X⸩), 0 < a → 0 < b → a.Coprime b → w371391 a y → w371391 b z → y ∈ C'.ring →
      z ∈ C'.ring → ∃ F, w707149 a b y z F := fun a b y z ha hb hab hy hz hy' hz' =>
    (hs.relation R' a b y z ha hb hab hy hz).2.2.2 g C' hd w573381 hy' hz'
  have w046396 : ∀ (j : ℕ) (w : ℤ), j < 4 * g + 2 → -(2 * g : ℤ) ≤ w → w ≤ ((4 * g + 2) ^ 2 : ℕ) →
      C'.c j w = ρ (x (j, w)) := by
    intro j w hj hw1 w503105
    refine hc (j, w) ?_
    simp only [w740608, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    push_cast at w503105 ⊢
    exact ⟨hj, hw1, w503105⟩
  have hchain : ∀ k ≤ 2 * g + 1, (v113546 hF hP g t x k).map ρ = C'.f (2 * g + k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hn.1]; exact BaseChange.w611220 ρ _ 1 |>.trans (by rw [map_one])
    | succ k ih =>
      have ih := ih (by omega)
      have w532320 : 0 < 2 * g + k := by omega
      have hcop : (2 * g + k).Coprime (2 * g + k + 1) :=
        Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      have hm1 : w371391 (2 * g + k) (C'.f (2 * g + k)) := w295639 _ (by omega)
      have w304552 : w371391 (2 * g + k + 1) (C'.f (2 * g + k + 1)) := w295639 _ (by omega)
      obtain ⟨F', hF'⟩ := hrel _ _ _ _ w532320 (by omega) hcop hm1 w304552 (w633072 _) (w633072 _)
      rw [← ih] at hF'
      rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
      show (w748318 hF hP (2 * g + k) (2 * g + k + 1) (w665335 g t (2 * g + k)) (v113546 hF hP g t x k)
        (w882080 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))).map ρ = _
      refine w211092 hF hP ρ w532320 (by omega) hcop (w621145 ht w532320 (by omega))
        (w608243 hF hP x hg ht (by omega)) (w618027 _ _ _) w304552 hF' ?_
      · intro w hw1 w503105
        have hwb : w ≤ (4 * g + 2) ^ 2 := w503105.trans (by nlinarith)
        rw [w165456 _ _ _ hw1 hwb]
        exact w046396 (2 * g + k + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
  have w800715 : ∀ h, 0 < h → h < 2 * g → h ∉ S →
      (w197366 hF hP g t x h).map ρ = C'.f (2 * g + 1) + C'.f h := by
    intro h h0 h2 hS'
    have hh : h ∉ C'.w658876 := w473837 ▸ hS'
    have hnot : ∀ i, 2 * g ≤ i → i ∉ C'.w658876 := fun i hi hi' => by
      have := (w573381.range i hi').2; omega
    have hz : w371391 (2 * g + 1) (C'.f (2 * g + 1) + C'.f h) := by
      have hm := w295639 (2 * g + 1) (by omega)
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hm.1, w573381.w730648 h hh (2 * g + 1) (hnot _ (by omega))]
        simp only [show 2 * g + 1 ≠ h by omega, ↓reduceIte, add_zero]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [HahnSeries.coeff_add, hm.2 _ hn, w573381.w730648 h hh i (hnot _ (by omega))]
        simp only [show i ≠ h by omega, ↓reduceIte, add_zero]
    have w918091 : 0 < 2 * g := by omega
    have hcop : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    obtain ⟨F', hF'⟩ := hrel _ _ _ _ w918091 (by omega) hcop (w295639 _ le_rfl) hz (w633072 _) (add_mem (w633072 _) (w633072 _))
    have w783849 := hchain 0 (by omega)
    rw [Nat.add_zero] at w783849
    rw [← w783849] at hF'
    refine w211092 hF hP ρ w918091 (by omega) hcop (w621145 ht w918091 (by omega))
      (w608243 hF hP x hg ht (k := 0) (by omega)) (w618027 _ _ _) hz hF' ?_
    · intro w hw1 w503105
      have hwb : w ≤ (4 * g + 2) ^ 2 := w503105.trans (by nlinarith)
      rw [w165456 _ _ _ hw1 hwb, map_add, HahnSeries.coeff_add]
      have e1 := w046396 (2 * g + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
      have e2 := w046396 h ((w : ℤ) + h - (2 * g + 1)) (by omega) (by omega)
        (by have : (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast hwb
            omega)
      simp only [w569116.c] at e1 e2
      rw [show (w : ℤ) + h - (2 * g + 1) - (h : ℕ) = (w : ℤ) - ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring] at e2
      rw [e1, e2]
  have w264725 : ∀ j, (w617960 g (v929462 hF hP g S t x) j).map ρ = C'.f j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · rw [w400133 _ hj]
      unfold v929462
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; rw [w573381.one]; ext n; simp [HahnSeries.coeff_one]
      simp only [h0, ↓reduceIte]
      by_cases w839087 : j ∈ S
      · simp only [w839087, ↓reduceIte]; rw [w573381.zero j (w473837 ▸ w839087)]; ext n; simp
      simp only [w839087, ↓reduceIte]
      by_cases hj2 : j < 2 * g
      · simp only [hj2, ↓reduceIte]
        rw [← BaseChange.v907323, map_sub, BaseChange.v907323,
          BaseChange.v907323, w800715 j (by omega) hj2 w839087, hchain 1 (by omega)]
        ring
      · simp only [hj2, ↓reduceIte]
        rw [hchain _ (by omega)]
        congr 1; omega
    · replace hj : 4 * g + 1 < j := by omega
      rw [w357057 _ hg hj, w369326      C' w573381 (show 4 * g ≤ j by omega), ← BaseChange.v907323,
        map_sub, map_mul, map_sum]
      have e2 : BaseChange.v938832 ρ    (v929462 hF hP g S t x (2 * g)) = C'.f (2 * g) := by
        rw [BaseChange.v907323,         ← w400133 (v929462 hF hP g S t x) (show 2 * g ≤ 4 * g + 1 by omega)]
        exact ih _ (by omega)
      have w694113 : BaseChange.v938832 ρ (w617960 g (v929462 hF hP g S t x) (j - 2 * g)) = C'.f (j - 2 * g) :=
        ih _ (by omega)
      rw [e2, w694113]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [BaseChange.v907323, BaseChange.v916809, ih l (Finset.mem_range.1 hl), ← HahnSeries.map_coeff,
        ← BaseChange.v907323, map_mul,  w694113, BaseChange.v907323,
        ← w400133 (v929462 hF hP        g S t x) (show 2 * g ≤ 4 * g + 1 by omega), ih _ (by omega)]
  obtain ⟨w100742, f'⟩ := C'
  simp only at w473837 w264725
  subst w473837
  simp only [w482450, w569116.map]
  congr 1
  funext j
  exact w264725 j

section Bounds
open w200779.w957224

private theorem w941139 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) (n : ℕ) : ν (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : R) + 1) ≤ ν (n : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

private theorem w060261 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) {g : ℕ} {t : R} (w301836 : ν t ≤ 2)
    (a : ℕ) : ν (w665335 g t a) ≤ 2 ^ ex^[5] g := by
  unfold w665335
  have hn : small g / a ≤ small g := Nat.div_le_self _ _
  have hs := w785985 g
  have h5 : 2 * ex^[4] g + 1 ≤ ex^[5] g := by
    rw [Function.iterate_succ_apply']
    exact w196191 _
  have hlt : ex^[5] g < 2 ^ ex^[5] g := Nat.lt_two_pow_self
  have key : ((small g / a : ℕ) : ℝ) * 2 ≤ 2 ^ ex^[5] g := by
    have : (small g / a) * 2 ≤ 2 ^ ex^[5] g := by omega
    exact_mod_cast this
  calc ν (((small g / a : ℕ) : R) * t) ≤ ν ((small g / a : ℕ) : R) * ν t := map_mul_le_mul ν _ _
    _ ≤ ((small g / a : ℕ) : ℝ) * 2 :=
      mul_le_mul (w941139 ν h1 _) w301836 (apply_nonneg ν _) (Nat.cast_nonneg _)
    _ ≤ 2 ^ ex^[5] g := key

private theorem w006661 (hb : w899759) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : w488775 ν s y)
    (hs : s ≤ s') : w488775 ν s' y :=
  ((hb R ν h1).2.1 s y h).1 s' hs

private theorem w083196 (hb : w899759) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩} (hs : 1 ≤ s)
    (hy : w488775 ν s y) (hz : w488775 ν s z) : w488775 ν (2 * s) (y - z) := by
  have hz' : w488775 ν s (-z) := ((hb R ν h1).2.1 s z hz).2.1
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 ^ s := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := (hb R ν h1).2.2.1 (Fin 2) Finset.univ ![y, -z] s hcard (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

private theorem w085994 (hb : w899759) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {b M s : ℕ} (c : ℕ → R)
    (hbs : b ≤ s) (hM : M + 1 ≤ 2 ^ s) (hc : ∀ w, ν (c w) ≤ 2 ^ s) : w488775 ν (2 * s) (w882080 b M c) := by
  unfold w882080
  refine (hb R ν h1).2.2.1 ℕ (Finset.range (M + 1)) _ s (by simpa using hM) fun w _ => ?_
  refine (hb R ν h1).1 s _ _ (by omega) ?_
  split_ifs
  · exact h1.trans (one_le_pow₀ (by norm_num))
  · exact hc w

private theorem w582612 (hb : w899759) (hF : w411010) (hP : w679426) {a b : ℕ} {ta : R} {y u : R⸨X⸩}
    (ha : 0 < a) (hb' : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : w371391 a y) (hu : w371391 b u)
    {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} (habs : a * b ≤ s) (w082701 : ν ta ≤ 2 ^ s) (w336925 : w488775 ν s y)
    (hus : w488775 ν s u) : w488775 ν (ex^[6] s) (w748318 hF hP a b ta y u) := by
  have w365541 := w336281 hF ha hb' hab hy hu
  have hcoeff := ((hF R a b y u ha hb' hab hy hu).2 _ w365541).2.2 ν s h1 w336925 hus habs
  have hspec := w118312 hF hP ha hb' hab ht hy hu
  have hle : s ≤ ex^[3] s := le_trans (Nat.le_add_left s 3) (w247299 3 s)
  have := (hP R a b ta y (w718767 hF a b y u) ha hb' ht hy w365541.1).2 _ ν (ex^[3] s) hspec.1 hspec.2 h1
    (w082701.trans (pow_le_pow_right₀ (by norm_num) hle)) (w006661 hb h1 w336925 hle) (habs.trans hle) hcoeff
  rwa [show 6 = 3 + 3 from rfl, Function.iterate_add_apply]

private theorem w307132 (hb : w899759) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {g b : ℕ} (c : ℕ → R)
    (hbg : b ≤ 4 * g + 2) (hc : ∀ w, ν (c w) ≤ 4) : w488775 ν (ex^[3] g) (w882080 b ((4 * g + 2) ^ 2) c) := by
  have hsq := w850564 g
  have w547274 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have w112245 : 2 ≤ ex^[2] g := le_trans (by omega) (w247299 2 g)
  have w462571 : ex^[2] g < 2 ^ ex^[2] g := Nat.lt_two_pow_self
  refine w006661 hb h1 (w085994 hb h1 (s := ex^[2] g) c (by omega) (by omega) fun w => ?_) ?_
  · calc ν (c w) ≤ 4 := hc w
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ex^[2] g := pow_le_pow_right₀ (by norm_num) w112245
  · rw [Function.iterate_succ_apply' ex 2 g]
    have := w196191 (ex^[2] g)
    omega

private theorem w185309 (hb : w899759) (hF : w411010) (hP : w679426) {g : ℕ} {t : R} {x : ℕ × ℤ → R} (hg : 0 < g)
    (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (w301836 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) {k : ℕ}
    (hk : k ≤ 2 * g + 1) : w488775 ν (ex^[6 * k + 7] g) (v113546 hF hP g t x k) := by
  induction k with
  | zero =>
    have : 2 * g + 1 ≤ ex^[7] g := (w196191 g).trans (w984922 (by norm_num : 1 ≤ 7) g)
    refine (hb R ν h1).1 _ _ _ ?_ (h1.trans (one_le_pow₀ (by norm_num)))
    simp only [Nat.mul_zero, Nat.zero_add]
    push_cast
    omega
  | succ k ih =>
    have hsq := w850564 g
    have hA : ex^[3] g ≤ ex^[6 * k + 7] g := w984922 (by omega) g
    have h2 : ex^[2] g ≤ ex^[6 * k + 7] g := w984922 (by omega) g
    have h5 : ex^[5] g ≤ ex^[6 * k + 7] g := w984922 (by omega) g
    have w724196 := w307132 hb h1 (g := g) (b := 2 * g + k + 1) (fun w => x (2 * g + k + 1, w))
      (by omega) fun w => (hx _).trans (by norm_num)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ ex^[6 * k + 7] g :=
      calc (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (4 * g + 2) ^ 2 := (pow_two _).symm
        _ ≤ ex^[6 * k + 7] g := hsq.trans h2
    have w432456 := w582612 hb hF hP (a := 2 * g + k) (b := 2 * g + k + 1) (by omega) (by omega)
      (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (w621145 ht (by omega) (by omega))
      (w608243 hF hP x hg ht (by omega)) (w618027 _ _ _) h1 hab
      ((w060261 ν h1 w301836 _).trans (pow_le_pow_right₀ (by norm_num) h5)) (ih (by omega))
      (w006661 hb h1 w724196 hA)
    rw [show 6 * (k + 1) + 7 = 6 + (6 * k + 7) by ring, Function.iterate_add_apply]
    exact w432456

private theorem w232515 (hb : w899759) (hF : w411010) (hP : w679426) {g : ℕ} {t : R} {x : ℕ × ℤ → R}
    (hg : 0 < g) (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (w301836 : ν t ≤ 2)
    (hx : ∀ p, ν (x p) ≤ 2) (h : ℕ) :
    w488775 ν (ex^[14] g) (w197366 hF hP g t x h - v113546 hF hP g t x 1) := by
  have hsq := w850564 g
  have h0 := w185309 hb hF hP hg ht h1 w301836 hx (k := 0) (by omega)
  have w860464 := w185309 hb hF hP hg ht h1 w301836 hx (k := 1) (by omega)
  have w724196 := w307132 hb h1 (g := g) (b := 2 * g + 1)
    (fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1))) (by omega) fun w =>
      (map_add_le_add ν _ _).trans (by linarith [hx (2 * g + 1, w), hx (h, (w : ℤ) + h - (2 * g + 1))])
  have hab : 2 * g * (2 * g + 1) ≤ ex^[7] g :=
    calc 2 * g * (2 * g + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4 * g + 2) ^ 2 := (pow_two _).symm
      _ ≤ ex^[7] g := hsq.trans (w984922 (by norm_num) g)
  have w432456 := w582612 hb hF hP (a := 2 * g) (b := 2 * g + 1) (by omega) (by omega)
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (w621145 ht (by omega) (by omega))
    (w608243 hF hP x hg ht (k := 0) (by omega)) (w618027 _ _ _) h1 hab
    ((w060261 ν h1 w301836 _).trans (pow_le_pow_right₀ (by norm_num) (w984922 (by omega) g)))
    h0 (w006661 hb h1 w724196 (w984922 (by omega) g))
  have w833937 : w488775 ν (ex^[13] g) (w197366 hF hP g t x h) := by
    rw [show 13 = 6 + 7 from rfl, Function.iterate_add_apply]
    exact w432456
  have hs : 1 ≤ ex^[13] g := le_trans (by omega) (w247299 13 g)
  refine w006661 hb h1 (w083196 hb h1 hs w833937 w860464) ?_
  rw [Function.iterate_succ_apply' ex 13 g]
  have := w196191 (ex^[13] g)
  omega

private theorem w611893 (hb : w899759) (hF : w411010) (hP : w679426) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) (ν : RingSeminorm R) (h1 : ν 1 ≤ 1)
    (w301836 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) (j : ℕ) :
    w488775 ν (ex^[20 * (g + j + 1)] g) ((w482450 hF hP g S t x).f j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  show w488775 ν _ (w617960 g (v929462 hF hP g S t x) j)
  by_cases hj : j ≤ 4 * g + 1
  · rw [w400133 _ hj]
    unfold v929462
    split_ifs with h0 w839087 w800715
    · rw [← HahnSeries.single_zero_one]
      exact (hb R ν h1).1 _ _ _ (by simp) (h1.trans (one_le_pow₀ (by norm_num)))
    · refine ⟨fun n _ => by simp, fun w => ?_⟩
      simp only [HahnSeries.coeff_zero, map_zero]
      positivity
    · exact w006661 hb h1 (w232515 hb hF hP hg ht h1 w301836 hx j) (w984922 (by omega) g)
    · exact w006661 hb h1 (w185309 hb hF hP hg ht h1 w301836 hx (k := j - 2 * g) (by omega))
        (w984922 (by omega) g)
  · rw [w357057 _ hg (by omega)]
    set B := v929462 hF hP g S t x
    set S' := ex^[20 * (g + j)] g with hS'
    have hT : ∀ l < j, w488775 ν S' (w617960 g B l) := fun l hl =>
      w006661 hb h1 (ih l hl) (w984922 (by omega) g)
    have w347809 : w488775 ν S' (B (2 * g)) := by
      rw [← w400133 B (by omega : 2 * g ≤ 4 * g + 1)]
      exact hT _ (by omega)
    have hP' : w488775 ν (2 * S' + 1) (B (2 * g) * w617960 g B (j - 2 * g)) :=
      ((hb R ν h1).2.1 S' _ w347809).2.2.2.2.1 _ (hT _ (by omega))
    set w649985 := ex (2 * S' + 1) with hS2
    have w639332 : ∀ l : ℕ, ν ((B (2 * g) * w617960 g B (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ w649985 := fun l =>
      ((hb R ν h1).2.1 _ _ hP').2.2.2.2.2 _ (by omega)
    have hlt := w778249 (2 * S' + 1)
    have w763946 : S' ≤ w649985 := by omega
    have w220495 : ∀ l ∈ Finset.range j, w488775 ν (2 * w649985)
        ((B (2 * g) * w617960 g B (j - 2 * g)).coeff (-(l : ℤ)) • w617960 g B l) := fun l hl =>
      ((hb R ν h1).2.1 w649985 _ (w006661 hb h1 (hT l (Finset.mem_range.1 hl)) w763946)).2.2.2.1 _ (w639332 l)
    have w586300 : j ≤ S' := le_trans (by omega) (w247299 (20 * (g + j)) g)
    have w462571 : 2 * w649985 < 2 ^ (2 * w649985) := Nat.lt_two_pow_self
    have hsum := (hb R ν h1).2.2.1 ℕ (Finset.range j) _ (2 * w649985) (by simp; omega) w220495
    have hdiff := w083196 hb h1 (s := 2 * (2 * w649985)) (by omega) (w006661 hb h1 hP' (by omega)) hsum
    refine w006661 hb h1 hdiff ?_
    have e1 : 8 * w649985 ≤ ex w649985 := w266940 w649985
    have e2 : ex w649985 ≤ ex^[3] S' :=
      w197458 (w197458 (w196191 S'))
    have w694113 : ex^[3] S' ≤ ex^[20 * (g + j + 1)] g := by
      rw [show 20 * (g + j + 1) = 20 + 20 * (g + j) by ring, Function.iterate_add_apply]
      exact w984922 (by norm_num) S'
    omega

end Bounds

theorem w946590 : w240397 := by
  intro hs hb hF hP R _ g S t x hg hS ht
  exact ⟨w482450 hF hP g S t x, rfl, fun R' _ ρ => ⟨w925519 (w562247 hF hP x hg hS ht) ρ,
    fun C' hd w573381 hn w473837 hc => w196416 hs hF hP hg ht ρ C' hd w573381 hn w473837 hc⟩,
    fun ν h1 w301836 hx j => w611893 hb hF hP hg ht ν h1 w301836 hx j⟩

end w439130.w705092.w541206.v228379
