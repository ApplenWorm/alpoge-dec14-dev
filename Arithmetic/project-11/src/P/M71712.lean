import P.M28350
import P.M02608
import P.M08066

noncomputable section

namespace w403962.w506519

open MvPolynomial w548559

def v225764 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → w759676.w049458 R s
    m) (M' : R)
    (N : ℕ) (Q : w759676.w049458 R s m) : w759676.w049458 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem w369012 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : w759676.w440855 K R s H) {M M' : R} {g : ℕ} (w432643 : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (w992719 Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (w992719 Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, w432643, one_pow, mul_one]

private theorem w007457 {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem w891024 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem w806716 (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (w759676.w272743 p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [w759676.w272743, mul_ite]

private theorem w100685 (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (w759676.w087422 p) b : ℤ) -
        ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w759676.w272743 p i) b : ℤ) := by
  simp only [w891024, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (w549586 g i₀ i : ℤ) * ((b v : ℤ) * (w759676.w272743 p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (w549586 g i₀ i : ℤ) * (w759676.w272743 p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, w806716 p (fun i => (w549586 g i₀ i : ℤ)) v]
  simp only [w759676.w087422]
  push_cast
  ring

private theorem w645530 {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : w759676.w440855 K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        w759676.w049458 R s m) (Q : w759676.w049458 R s m)
    (w432643 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (w800729 : ∀ b ∈ Q.support, v448075 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    w002191 p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (v225764 i₀ η M' (l * p ^ m) Q) := by
  set Ψ := w466199 p K Φ m g α i₀
  let φ : Fin s × Fin m → w759676.w049458 R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let w353121 : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have w329077 : ∀ v, C (M' ^ w759676.w272743 p i₀ v) * φ v ∈ Ψ.F (w353121 v) := by
    intro v
    by_cases w573381 : v.1 = i₀
    · have h := (w082560 Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, w353121, w759676.w272743, w549586, w573381]
      exact_mod_cast h
    · simpa [φ, w353121, w759676.w272743, w573381] using w982819 Φ m g α i₀ v
  rw [← w082560 Φ m, v225764, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨w695075, hwt, -⟩ := w800729 b hb
  obtain ⟨U, hU, w382373⟩ := w369012 Φ w432643 hM hM' (l * p ^ m)
    (Finsupp.weight (w759676.w272743 p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (w695075 i₀)).1])
    (by zify; linarith [(abs_le.mp (w695075 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ w759676.w272743 p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← w007457 (τ := Fin s × Fin m) (w759676.w272743 p i₀) M' b, w382373, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * w353121 v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [w100685 p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (w759676.w087422 p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w759676.w272743 p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (w695075 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact w213167 Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (w501555 Φ m g α i₀ D _ (hD b)) (w501555 Φ m g α i₀ _ U hU))
    (w104459 Ψ b.support _ _ fun v _ => w797579 Ψ (w329077 v) (b v))

theorem w735655 {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : w759676.w440855 K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        w759676.w049458 R s m) (Q : w759676.w049458 R s m)
    (w432643 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (w800729 : ∀ b ∈ Q.support, v448075 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    w821299 (w759676.w087422 p) w₀ (v225764 i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, v448075 p l y w₀ b →
        (v225764 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := w645530 Φ i₀ η Q w432643 hM hM' hη w800729 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w759676.w272743 p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have w512847 : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (w759676.w087422 p) b : ℤ) := by omega
    have w728137 : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (w759676.w087422 p) b : ℤ) :=
            by gcongr
    simp only [w808482]
    push_cast at w728137 ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨w695075, -, w503105⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have w924030 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w759676.w272743 p i) b : ℤ) ≤
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (w549586 g i₀ i : ℤ) ≤ 8 * g := by
        unfold w549586; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (w695075 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (w759676.w272743 p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ w549586 g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (w759676.w087422 p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast w503105
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (w759676.w087422 p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have w694113 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have w033666 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [w808482]
    push_cast at hsum ⊢
    linarith

end w403962.w506519
