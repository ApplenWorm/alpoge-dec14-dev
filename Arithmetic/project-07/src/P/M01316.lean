module

public import P.M92882

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w560388.w112401
open w357961.w080701 w357961.w080701.w264258
open Finset hiding antidiagonal mem_antidiagonal
open Finset.HasAntidiagonal
variable {K : Type} [Field K] {M : w322504.{0} K} {σ : Type} [Fintype σ] [DecidableEq σ]

section Hom
variable {E : Type} [Ring E] [Algebra K E]

def hom (τ : σ → K) (c : MvPowerSeries σ E) (k : ℕ) : E :=
  ∑ I ∈ finsuppAntidiag univ k, (∏ j, τ j ^ I j) • MvPowerSeries.coeff I c

theorem w905870 {I : σ →₀ ℕ} {k : ℕ} : I ∈ finsuppAntidiag univ k ↔ I.degree = k := by
  simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem w110854 (τ : σ → K) (c d : MvPowerSeries σ E) (k : ℕ) :
    hom τ (c * d) k = ∑ l ∈ antidiagonal k, hom τ c l.1 * hom τ d l.2 := by
  simp only [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, smul_mul_smul_comm, ← sum_product',
    sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1 + x.2.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, w905870, mem_antidiagonal, mem_product, and_self, and_true] at h ⊢
    rw [← map_add, h.2, h.1]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, w905870, mem_antidiagonal, mem_product, and_true] at h ⊢
    rw [map_add, h.2.1, h.2.2, h.1]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    rw [← h.2]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, w905870, mem_product] at h
    rw [← h.2.1, ← h.2.2]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [← h.2, Finsupp.add_apply, pow_add, prod_mul_distrib]

theorem w616951 (τ : σ → K) (k : ℕ) : hom τ (1 : MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hom, hk]
  · refine sum_eq_zero fun I hI => ?_
    rw [MvPowerSeries.coeff_one, ite_eq_right, smul_zero]
    rintro rfl
    exact hk (w905870.1 hI).symm

def w274079 (j : σ) (c : ℕ → E) : MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0

omit [Fintype σ] in
theorem w119359 (j : σ) (c : ℕ → E) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (w274079 j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl

theorem w937418 (τ : σ → K) (j : σ) (c : ℕ → E) (k : ℕ) : hom τ (w274079 j c) k = τ j ^ k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (w905870.2 (Finsupp.degree_single _ _)) fun I hI w713276 => ?_]
  · rw [w119359, Finsupp.single_eq_same, ite_eq_left rfl, prod_eq_single_of_mem j (mem_univ j) fun i _ hi => ?_,
      Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hi, pow_zero]
  · rw [w119359, ite_eq_right, smul_zero]
    intro h
    have hk := w905870.1 hI
    rw [h, Finsupp.degree_single] at hk
    exact w713276 (hk ▸ h)
end Hom

variable (G : w067741 M) (A : Subalgebra K M.tov747052.w775052)

structure w599573 (f : (σ → K) → M.tov747052.w775052) (c : MvPowerSeries σ M.tov747052.w775052) : Prop where
  zero : MvPowerSeries.coeff 0 c = 1
  deg : ∀ I a, G.π a * MvPowerSeries.coeff I c = MvPowerSeries.coeff I c * G.π (a + I.degree)
  up : ∀ τ a b, b < a → G.π a * f τ * G.π b = 0
  poly : ∀ τ a (k : ℕ), G.π a * f τ * G.π (a + k) = hom τ c k * G.π (a + k)
  mem : ∀ τ, f τ ∈ A
  coeff_mem : ∀ I, MvPowerSeries.coeff I c ∈ A

namespace w599573
variable {G A} {f g : (σ → K) → M.tov747052.w775052} {c d : MvPowerSeries σ M.tov747052.w775052}

theorem w287917 (h : w599573 G A f c) (τ : σ → K) (a : ℤ) (k : ℕ) : G.π a * hom τ c k = hom τ c k * G.π (a + k) := by
  rw [hom, mul_sum, sum_mul]
  exact sum_congr rfl fun I hI => by rw [mul_smul_comm, smul_mul_assoc, h.deg, w905870.1 hI]

theorem v122109 : w599573 G A (1 : (σ → K) → M.tov747052.w775052) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by
    rw [MvPowerSeries.coeff_one]
    split_ifs with hI
    · simp [hI]
    · simp
  up τ a b hab := by rw [Pi.one_apply, mul_one, G.w775305 a b hab.ne']
  poly τ a k := by
    rw [Pi.one_apply, mul_one, w616951]
    split_ifs with hk
    · simp [hk, G.idem]
    · rw [G.w775305 a _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]

private theorem v651521 (h : w599573 G A f c) (h' : w599573 G A g d) (τ : σ → K) {a b e : ℤ} (he : e < a ∨ b < e) :
    G.π a * f τ * G.π e * (g τ * G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]

theorem mul (h : w599573 G A f c) (h' : w599573 G A g d) : w599573 G A (f * g) (c * d) where
  zero := by simp [MvPowerSeries.coeff_mul, -MvPowerSeries.coeff_zero_eq_constantCoeff, h.zero, h'.zero]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun J w513829 => ?_
    rw [← mul_assoc, h.deg, mul_assoc, h'.deg, mul_assoc, ← mem_antidiagonal.1 w513829, map_add, Nat.cast_add, add_assoc]
  up τ a b hab := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ)]
    exact w355193 G fun e => v651521 h h' τ (by omega)
  poly τ a k := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ), w110854, sum_mul,
      w026292 G ((antidiagonal k).image fun l => a + l.1) fun e he => v651521 h h' τ ?_, sum_image ?_]
    · refine sum_congr rfl fun l hl => ?_
      have second := h'.poly τ (a + l.1) l.2
      have commute := h'.w287917 τ (a + l.1) l.2
      rw [add_assoc, ← Nat.cast_add, mem_antidiagonal.1 hl] at second commute
      rw [h.poly, mul_assoc, ← mul_assoc (G.π _), second, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 (mem_coe.1 hl)
      have := mem_antidiagonal.1 (mem_coe.1 hl')
      simp only at e
      exact Prod.ext (by omega) (by omega)
    · by_contra w681963
      exact he (mem_image.2 ⟨((e - a).toNat, (a + k - e).toNat), mem_antidiagonal.2 (by simp only; omega),
        by simp only; omega⟩)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun J _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end w599573

variable {G A}

theorem w625725 (l : List ((σ → K) → M.tov747052.w775052)) (h : ∀ f ∈ l, ∃ c, w599573 G A f c) :
    ∃ c, w599573 G A l.prod c :=
  List.prod_induction (fun f => ∃ c, w599573 G A f c) (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩) ⟨1, w599573.v122109⟩ h

theorem w866945 {u : M.tov747052.w775052} {f : K → M.tov747052.w775052}
    (closed : ∀ x, (∀ a b, G.π a * x * G.π b ∈ A) → x ∈ A) (hπ : ∀ a, G.π a ∈ A) (hu : u ∈ A)
    (up : ∀ a b, b < a → G.π a * u * G.π b = 0) (diag : ∀ a, G.π a * u * G.π a = G.π a)
    (hf : ∀ t a b, G.π a * f t * G.π b = t ^ (b - a).toNat • (G.π a * u * G.π b)) (j : σ) :
    ∃ c, w599573 G A (fun τ : σ → K => f (τ j)) c := by
  choose U hU using fun i : ℕ => G.v378646 fun b => G.π (b - i) * u
  have deg : ∀ (i : ℕ) a, G.π a * U i = U i * G.π (a + i) := fun i a => G.w061948 fun b => by
    rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (a + i) b with rfl | hb
    · rw [G.idem (a + i), hU, add_sub_cancel_right, G.idem]
    · rw [G.w775305 _ _ hb, G.w775305 a _ (by omega), zero_mul, zero_mul, mul_zero]
  refine ⟨w274079 j U, ?_, fun I a => ?_, fun τ a b hab => ?_, fun τ a k => ?_, fun τ => closed _ fun a b => ?_,
    fun I => ?_⟩
  · rw [w119359, ite_eq_left (by simp)]
    exact G.w061948 fun b => by rw [hU]; simp [diag]
  · rw [w119359]
    split_ifs with hI
    · rw [deg]
      conv_rhs => rw [hI, Finsupp.degree_single, Finsupp.single_eq_same]
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, w937418, smul_mul_assoc, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf]
    exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [w119359]
    split_ifs
    · refine closed _ fun a b => ?_
      rw [mul_assoc, hU]
      exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
    · exact A.zero_mem

theorem w720721 {u : M.tov747052.w775052} (up : ∀ a b, b < a → G.π a * u * G.π b = 0) {t : K} (ht : t ≠ 0) (a b : ℤ) :
    G.π a * (G.v688623 (fun i => t⁻¹ ^ i) * u * G.v688623 fun i => t ^ i) * G.π b =
      t ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [w100972]
  rcases lt_or_ge b a with hb | hb
  · rw [up a b hb, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem w822807 {u : M.tov747052.w775052} (up : ∀ a b, b < a → G.π a * u * G.π b = 0)
    (diag : ∀ a, G.π a * u * G.π a = G.π a) (a b : ℤ) :
    G.π a * 1 * G.π b = (0 : K) ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [mul_one, G.w775305 a b hab.ne, zero_pow (by omega), zero_smul]
  · simp [diag, G.idem]
  · rw [mul_one, G.w775305 a b hab.ne', up a b hab, smul_zero]

variable {G' : w067741 M} (h : ∀ i, G'.v269580 i = G.v269580 i) (φ : ℤ → K)
include h

theorem w706167 {a b : ℤ} (hab : b < a) : G.π a * G'.v688623 φ * G.π b = 0 := w355193 G' fun e => by
  rw [mul_assoc (G.π a), G'.w984951, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_ge e a with he | he
  · rw [w672260 h he, zero_mul, smul_zero]
  · rw [mul_assoc, w672260 (fun i => (h i).symm) (hab.trans_le he), mul_zero, smul_zero]

theorem w649141 (a : ℤ) : G.π a * G'.v688623 φ * G.π a = φ a • G.π a := by
  rw [w143452 G' a fun e he => ?_, mul_assoc (G.π a), G'.w984951, mul_smul_comm, smul_mul_assoc, w385906 h]
  rw [mul_assoc (G.π a), G'.w984951, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_gt_of_ne he with he | he
  · rw [w672260 h he, zero_mul, smul_zero]
  · rw [mul_assoc, w672260 (fun i => (h i).symm) he, mul_zero, smul_zero]

end w357961.w560388.w112401
