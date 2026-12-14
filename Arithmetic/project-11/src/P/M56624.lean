import P.M34718
import P.M70770
import P.M14673
import P.M98738
import P.M64786
import P.M98400
import P.M78089

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w466854

open w357961 w357961.w075803 w903466 w403962.w982958

def w837426 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ}
        (S : w361980 d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.w152852 y → w660772 S Z a y e p m →
    w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.w475238 ∧
        2 * H < S.w475238 → F.v732368 s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j)) + S.w249695 k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.w247197 S / S.η + 2 * (k + 1) * T
    w660772 S (w626543 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v368323 s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', w505523 S Z (p - π') m'' → m' + m'' < S.w473136.card →
        k * w530450 S a 0 ^ 2 - μ - δ * w530450 S a 0 ≤ w225675 (F.v368323 s).w219048 * w530450 S a 0 ∧
            w225675 (F.v368323 s).w219048 ≤ k * w530450 S a 0 + δ

private theorem w473124 (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem w095671 {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → w226370} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w361980 d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.w473136) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (w186242 : 2 * k + 8 ≤ S.w475238)
    (hint : w004246 (fun j => a (α, j)) (fun j => a (γ, j)))
    (w421677 : ∀ (g : w354531) E, w239044 ((P : ℕ) ^ n) (w982874 g Z) E p →
      dist (A.w420401 P (g • y)) (S.w515110 P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (w418967 : dist (A.w420401 P (F.v368323 s)) (v568159 (K := AlgebraicClosure (ZMod P)) P
      (fun v => w910115 (N v : ZMod P)) (fun v => A.w420401 P (F.w220366.z v))
        (w910115 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w239044 ((P : ℕ) ^ n) Z E (p - π')) :
    let w056248 := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := w225675 (S.w515110 P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j)) +
      S.w249695 k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ w530770 (A.w420401 P (F.v368323 s)) (S.w515110 P w056248 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.w420401 P (F.v368323 s)) (S.w515110 P w056248 a) ≤ δ / k + √(2 * μ / k) ∧
      w225675 (A.w420401 P (F.v368323 s)) ≤ k * r + δ := by
  refine w814542 (P : ℕ) (A.res P) n (S.w515110 P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.w026591 P hP) (S.w305037 P hP α γ a k hαγ hint w186242) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) w418967
  have w274414 := w638604 _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have w495259 := w847934 _ _ _ _ _ π' w274414 (w938751 _ _ _ (F.w731602 v))
  rw [sub_add_cancel] at w495259
  simpa only [Int.cast_one, one_mul, F.w529160] using w421677 (F.translation v) _ w495259

theorem w692270 : w837426 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ w820612 _ hrep hint hk w527694 hadm hT
    δ μ m'
  obtain ⟨w186242, w021917⟩ := w527694
  obtain ⟨B, hB, w926297⟩ := w159718 S _ _ _ _
    (w473374 S Z _ y e p m hrep (w857399 S a).1 w820612)
    (w247893 F S s T hadm w021917 hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP w982678 E' w745764 => ?_⟩, fun m'' w887369 hcard => ?_⟩
  · obtain ⟨w421677, hnd, hinj, -, w418967⟩ := w926297 P hP w982678
    obtain ⟨E, hE, rfl⟩ :=
      w943663 _ Z E' (p - π') α γ s.2 s.1 hαγ (w473124 P n
          hnd) w745764
    rw [v746865.w817772]
    exact (w095671 F S s a e p hP hn hαγ hk w186242 hint w421677 hnd hinj w418967 E hE).2.1
  · obtain ⟨P, hP, ⟨w421677, hnd, hinj, -, w418967⟩, E, hE⟩ :=
      w612237 S _ _ (w159718 S _ _ _ _ ⟨B, hB', w926297⟩ w887369) hcard
    obtain ⟨w800715, -, w974735⟩ :=
      w095671 F S s a e p hP hn hαγ hk w186242 hint w421677 hnd hinj w418967 E hE
    have w845739 := (w638604 _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (w473124 P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = w056248 at w800715 w845739
    rw [(w509105 S P E a a hP hE.1).2.1] at w800715 w974735
    refine ⟨w800715.trans ?_, (w560912.w257955 (L := A.M.Sub Unit) A.mass _).trans
      ((v746865.w466093 P _).symm.trans_le w974735)⟩
    rw [← (w509105 S P w056248 a a hP w845739).2.1, ← v746865.w466093 P, w080701.Lift.w767305]
    have hip := w560912.w401340 (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.w420401 P (F.v368323 s)) (S.w515110 P w056248 a)
    rw [(S.w026591 P hP).mean _ a w845739, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((w248048 _ _).trans
      (mul_le_mul_of_nonneg_left
        (w560912.w257955 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (w603083 _)))

end w403962.w466854
