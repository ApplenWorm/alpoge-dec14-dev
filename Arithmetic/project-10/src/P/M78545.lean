module
public import P.M14627

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606.w727860
open MvPolynomial w548559 w439130.w966260.v052606

theorem w325248 {S : Type} [CommRing S] (Ψ : w560912 S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h

theorem w797579 {S : Type} [CommRing S] (Ψ : w560912 S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact w325248 Ψ (Ψ.mul ih h) (by push_cast; ring)

theorem w104459 {S ι : Type} [CommRing S] (Ψ : w560912 S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem w992719 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h

theorem w369012 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H)
    {M M' : R} {g : ℕ} (w432643 : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (w992719 Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (w992719 Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, w432643, one_pow, one_mul]

theorem w007457 {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

theorem w891024 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

variable (p : ℕ)

theorem w806716 {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (w125640 p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [w125640, mul_ite]

theorem w100685 {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (w944057 p) b : ℤ) - ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) := by
  simp only [w891024, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (w549586 g i₀ i : ℤ) * ((b v : ℤ) * (w125640 p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (w549586 g i₀ i : ℤ) * (w125640 p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    w806716 p (fun i => (w549586 g i₀ i : ℤ)) v]
  simp only [w944057]
  push_cast
  ring

variable (K : Type) [Field K]

theorem w645530 (hCF : w145357 p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : w943908 K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → w632181 R s m) (Q : w632181 R s m) (w432643 : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (w800729 : ∀ b ∈ Q.support, v448075 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    w002191 p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (v225764 i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, w659589, w221785⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have w329077 : ∀ v : Fin s × Fin m,
      C (M' ^ w125640 p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases w573381 : v.1 = i₀
    · have e1 : w125640 p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [w125640, w573381]
      have e2 : w549586 g i₀ v.1 = 4 * g := by simp         [w549586, w573381]
      have w694113 : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [w573381]
      rw [e1, e2, w694113]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : w125640 p i₀ v = 0 := by simp [w125640, w573381]
      have w694113 : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [w573381]
      rw [e1, w694113, pow_zero, map_one, one_mul]
      exact w221785 v
  unfold v225764
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨w695075, hwt, -⟩ := w800729 b hb
  obtain ⟨U, hU, w382373⟩ := w369012 Φ w432643 hM hM' (l * p ^ m) (Finsupp.weight (w125640 p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (w695075 i₀)).1]) (by zify; linarith [(abs_le.mp (w695075 i₀)).2])
  have hw := w007457 (τ := Fin s × Fin m) (w125640 p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ w125640 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, w382373, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [w100685 p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (w944057 p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (w695075 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (w659589 D _ (hD b)) (w659589 _ U hU))
    (w104459 Ψ b.support
      (fun v => (C (M' ^ w125640 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => w797579 Ψ (w329077 v) (b v)))

end w439130.w966260.v052606.w727860

open MvPolynomial w548559 w439130.w966260.v052606 in
theorem w439130.w966260.v052606.w007251 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w439130.w966260.v052606.w412580 p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q w432643 hM hM' hη w800729 hD
  have key := w439130.w966260.v052606.w727860.w645530 p K hCF Φ i₀ η Q w432643 hM hM' hη w800729 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, w512847⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have w776354 : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (w944057 p) b : ℤ) := by omega
    have w728137 : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (w944057 p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [w808482]
    push_cast at w728137 ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨w695075, -, w503105⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have w924030 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (w549586 g i₀ i : ℤ) * (Finsupp.weight (w125640 p i) b : ℤ) ≤
        ∑ i, (w549586 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ w549586 g i₀ i := by positivity
      have hr : (w549586 g i₀ i : ℤ) ≤ 8 * g := by
        unfold w549586; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (w695075 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (w125640 p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (w944057 p) b + y * (p : ℤ) ^ m := by exact_mod_cast w503105
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (w944057 p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w924030 hP) hg
    have w694113 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have w033666 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [w808482]
    push_cast at hsum ⊢
    linarith
