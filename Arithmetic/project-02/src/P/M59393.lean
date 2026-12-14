import P.M15797
import P.M81413
import P.M61021
import P.M90030
import P.M86184
import P.M69464

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379

open w938072 w373150 w913195

variable {g : ℕ}

private theorem w104209 {A B σ : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : ρ (aeval x Q) = aeval (ρ ∘ x) Q :=
  MvPolynomial.comp_aeval_apply x ρ.toIntAlgHom Q

private theorem w360944 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (C : w569116 A g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).v812463 co = ρ ∘ C.v812463 co := rfl

private theorem w941139 {A : Type} [CommRing A] (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (m : ℕ) :
    ν (m : A) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem w586498 {σ : Type} {k k' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 k P) (hk : k ≤ k') :
    v992012 k' P :=
  ⟨h.1.trans hk, h.2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩

private theorem w231464 {σ : Type} (k : ℕ) : v992012 k (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

private theorem v776495 {A : Type} [CommRing A] (C : w569116 A g) : C.map (RingHom.id A) = C := by
  cases C
  simp only [w569116.map, w569116.mk.injEq, true_and]
  funext j
  ext n
  rfl

private theorem w350429 (hg : 0 < g) : 2 * g ∣ small g :=
  Nat.dvd_factorial (by omega) (by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) (4 * g + 2)])

private theorem w330893 (hg : 0 < g) : (4 * g + 2) ^ 4 + 1 ≤ 10000 * g ^ 4 := by
  have : 4 * g + 2 ≤ 6 * g := by omega
  have h := Nat.pow_le_pow_left this 4
  rw [mul_pow] at h
  norm_num at h
  have := Nat.one_le_pow 4 g hg
  omega

private theorem w587554 (hg : 0 < g) : 20 * (g + (12 * (4 * g ^ 2 - 1) + 1) + 1) + 42 ≤ 10000 * g ^ 4 := by
  have h1 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h2 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h3 := Nat.one_le_pow 4 g hg
  omega

private theorem w687849 (hg : 0 < g) : 2 ≤ 10000 * g ^ 4 := by
  have := Nat.one_le_pow 4 g hg
  omega

private theorem w182919 (hg : 0 < g) :
    ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 2) * ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 3) ≤ w531275 g := by
  have h3 := w427104 hg
  have hK : (4 * g + 2) ^ 4 + 1 ≤ ex^[3] g := by
    refine le_trans ?_ h3
    exact w330893 hg
  have hE : 8 * g + 5 ≤ ex^[3] g := le_trans (by nlinarith [Nat.one_le_pow 4 g hg, Nat.le_self_pow (show 4 ≠ 0 by norm_num) g]) h3
  rw [← pow_add, show 4 * g + 2 + (4 * g + 3) = 8 * g + 5 by ring]
  refine (w309421 hK hE).trans (w296728 hg ?_)
  nlinarith [Nat.one_le_pow 4 g hg]

theorem w613607 : w497780 := by
  intro w915122 w445718 w848280 w433768 w728490 w086203 g N S co hg hS w065814 hrange
  obtain ⟨R, _, t, C, ht, w553929, hCS, hsurj, huniv, w700477⟩ := w728490 g N S co hg hS hrange
  set K := (4 * g + 2) ^ 4 with w423438
  set M := 12 * (4 * g ^ 2 - 1) + 1 with w357003
  set n₀ := 20 * (g + M + 1) with hn₀
  have hu : IsUnit (small g : R) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  set t₂ : R := ((small g / (2 * g) : ℕ) : R) * t with w697102
  have ht₂ : ((2 * g : ℕ) : R) * t₂ = 1 := by
    rw [w697102, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (w350429 hg), ht]
  let ι := (Fin (4 * g + 2) → Fin (K + 1)) × (Fin (4 * g + 3) → Fin (K + 1))
  let w128421 : ι → Fin (4 * g + 2) → ℕ := fun i h => (i.1 h : ℕ)
  let w518684 : ι → Fin (4 * g + 3) → ℕ := fun i h => (i.2 h : ℕ)
  have hd : ∀ i, ∃ d, C.w764988 t₂ (w128421 i) (w518684 i) d := fun i => w760857 w433768 w553929 hg hu ht₂ _ _
  choose d w256083 using hd
  obtain ⟨ν, w563615, w545573, hrep⟩ := w445718.1 R (Option (Fin N)) (fun o => o.elim t (C.v812463 co)) hsurj
  have w724196 := w427104 hg
  have w443202 : 3 ≤ n₀ := by omega
  have hn : 10000 * g ^ 4 ≤ ex^[n₀] g := w724196.trans (w496146 w443202 g)
  have hf : ∀ j ≤ M, w488775 ν (ex^[n₀] g) (C.f j) := by
    intro j hj
    have h := w700477 R (RingHom.id R) ν w563615 (w545573 none) (fun p => w545573 (some p)) j
    rw [v776495] at h
    exact ((w848280 R ν w563615).2.1 _ _ h).1 _ (w496146 (by omega) g)
  have w740289 : small g ≤ ex^[5] g := w526377 g
  have h2 : 2 ≤ ex^[5] g := (w687849 hg).trans (w724196.trans (w496146 (by norm_num) g))
  have w068953 : ν t₂ ≤ 2 ^ ex^[n₀] g := by
    have h1 : ν t₂ ≤ (small g / (2 * g) : ℕ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (w941139 ν w563615 _) (w545573 none) (apply_nonneg _ _)
        (Nat.cast_nonneg _))
    have h3 : (small g / (2 * g)) * 2 ≤ ex^[n₀] g :=
      ((Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)).trans
        (by rw [mul_comm]; exact w907253 h2 w740289)).trans (w496146 (by omega) g)
    refine h1.trans ?_
    exact_mod_cast (h3.trans (Nat.lt_two_pow_self).le)
  have hK : K ≤ ex^[n₀] g := (Nat.le_succ _).trans ((w330893 hg).trans hn)
  have w713990 : ∀ i, ν (d i) ≤ 2 ^ ex^[n₀ + 40] g := fun i =>
    w738544 w433768 w848280 hg (w256083 i) (w882896.w887295 w553929 le_rfl)
      (w882896.w887295 w553929 (by omega)) (w551201 w553929 (by omega) _) (w551201 w553929 (by omega) _)
      (fun F₁ hF₁ => w208957 w433768 w553929 hg ht₂ F₁ hF₁)
      (fun F₂ hF₂ y hy => w575361 w433768 w553929 hg hu _ _ F₂ hF₂ hy)
      ν w563615 n₀ hn hf w068953 (fun h => (Nat.le_of_lt_succ (i.1 h).2).trans hK)
      (fun h => (Nat.le_of_lt_succ (i.2 h).2).trans hK)
  set s := ex^[n₀ + 40] g with hs
  have hP : ∀ i, ∃ P, v992012 (s + 1) P ∧ aeval (fun o : Option (Fin N) => o.elim t (C.v812463 co)) P = d i :=
    fun i => hrep (d i) s (w713990 i)
  choose P hPb w513159 using hP
  have hP₀ : ∀ i, ∃ P₀ : MvPolynomial (Fin N) ℤ, v992012 ((s + 1) * (small g + 1)) P₀ ∧
      ∀ (A : Type) [CommRing A] (x : Fin N → A) (u : A), (small g : ℕ) * u = 1 →
        aeval x P₀ = (small g : A) ^ (s + 1) * aeval (fun o : Option (Fin N) => o.elim u x) (P i) :=
    fun i => w445718.2 (Fin N) (small g) (s + 1) (P i) (hPb i)
  choose P₀ w015742 w246597 using hP₀
  have hsize : (s + 1) * (small g + 1) ≤ w531275 g := by
    have w344415 : 2 ≤ s := h2.trans (w496146 (by omega) g)
    have hss : small g ≤ s := w740289.trans (w496146 (by omega) g)
    have hA : 2 * s ≤ ex^[n₀ + 41] g := w907253 w344415 le_rfl
    have hB : (2 * s) * (2 * s) ≤ ex^[n₀ + 42] g := w907253 hA hA
    have hC : (s + 1) * (small g + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    exact hC.trans (hB.trans (w296728 hg (w587554 hg)))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : Fintype.card ι ≤ w531275 g := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact w182919 hg
  refine ⟨fun l => if h : (l : ℕ) < Fintype.card ι then P₀ (e.symm ⟨l, h⟩) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact w586498 (w015742 _) hsize
    · exact w231464 _
  intro R' _ D hu' w675665 w547519 w868476 L _ _ ρ
  set D' := D.map ρ with hD'
  have w630283 : D'.v225906 := BaseChange.w121456 ρ w675665
  have w487911 : D'.v645707 := BaseChange.w358382 ρ w547519
  have w149333 : (small g : L) ≠ 0 := by
    have := hu'.map ρ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨ρ', w694965⟩ := huniv L D' w149333 w630283 w487911 (by rw [hD', ← w868476]; rfl)
  have w103856 : (small g : L) * ρ' t = 1 := by rw [← map_natCast ρ', ← map_mul, ht, map_one]
  have w107972 : ∀ i, ρ (aeval (D.v812463 co) (P₀ i)) = (small g : L) ^ (s + 1) * ρ' (d i) := by
    intro i
    rw [w104209, ← w360944, ← hD', ← w694965, w360944, ← w104209, w246597 i R (C.v812463 co) t ht,
      map_mul, map_pow, map_natCast, w513159]
  have hiff : ∀ i, ρ (aeval (D.v812463 co) (P₀ i)) ≠ 0 ↔ ρ' (d i) ≠ 0 := by
    intro i
    rw [w107972]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ w149333) h⟩
  have w655493 : ((2 * g : ℕ) : L) * ρ' t₂ = 1 := by rw [← map_natCast ρ', ← map_mul, ht₂, map_one]
  rw [w086203 L g D' (ρ' t₂) hg w149333 w655493 w630283]
  have w486332 : IsUnit (small g : L) := isUnit_iff_ne_zero.2 w149333
  constructor
  · rintro ⟨l, hl⟩
    dsimp only at hl
    split_ifs at hl with h
    · set i := e.symm ⟨l, h⟩
      refine ⟨w128421 i, w518684 i, ρ' (d i), fun h' => (Nat.le_of_lt_succ (i.1 h').2),
        fun h' => (Nat.le_of_lt_succ (i.2 h').2), ?_, (hiff i).1 hl⟩
      rw [← w694965]
      exact w219773 w433768 w553929 hg hu ht₂ (w256083 i) ρ'
    · exact absurd (by simp) hl
  · rintro ⟨b, b', d', hb, hb', hd', w453976⟩
    let i : ι := (fun h => ⟨b h, Nat.lt_succ_of_le (hb h)⟩, fun h => ⟨b' h, Nat.lt_succ_of_le (hb' h)⟩)
    have w521748 : w128421 i = b := rfl
    have w329337 : w518684 i = b' := rfl
    have w428092 : D'.w764988 (ρ' t₂) b b' (ρ' (d i)) := by
      rw [← w694965, ← w521748, ← w329337]
      exact w219773 w433768 w553929 hg hu ht₂ (w256083 i) ρ'
    have heq := w332910 w433768 w630283 hg w486332 w655493 hd' w428092
    refine ⟨⟨e i, (e i).2.trans_le hcard⟩, ?_⟩
    dsimp only
    simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hiff i, ← heq]
    exact w453976

end w439130.w705092.w541206.v228379
