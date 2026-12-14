import P.M39488
import P.M98400
import P.M78089
import P.M88122

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892.w727035.w236067
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v902892

theorem v537254 (w284669 : w026749) (w350770 : w623570) (w532858 : w663265) (hCA : w745676)
    {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (w186242 : 2 * k + 8 ≤ S.pmin)
    (hint : w004246 (fun j => a (α, j)) (fun j => a (γ, j)))
    (w421677 : ∀ (g : w354531) E, w395727 ((P : ℕ) ^ n) (w060389 g Z) E p →
        dist (A.w420401 P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (w418967 : dist (A.w420401 P (F.v892529 s)) (v568159 (K := AlgebraicClosure (ZMod P)) P
        (fun v => w910115 (N v : ZMod P))
        (fun v => A.w420401 P (F.E.z v)) (w910115 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w395727 ((P : ℕ) ^ n) Z E (p - π')) :
    let w056248 := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := w225675 (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j)) + S.w553183 k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ w530770 (A.w420401 P (F.v892529 s)) (S.ζ P w056248 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.w420401 P (F.v892529 s)) (S.ζ P w056248 a) ≤ δ / k + √(2 * μ / k) ∧
      w225675 (A.w420401 P (F.v892529 s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.w420401 P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := w284669 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := w350770 ((P : ℕ) ^ n) _ (w060389 (F.g v) Z) _ (p - π') π' h1 (w532858 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := w421677 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.w501155 v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.w553183 k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.w420401 P (F.E.z v)) (A.w420401 P (F.v892529 s))
    (S.w870895 P hP) (S.w246440 P hP α γ a k hαγ hint w186242) hn hαγ hk hE.1 hinj hnd hu w418967

theorem w568988 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem w807225 : w311976 := by
  intro hV hW hR _ _ _ _ hCA w845738
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w350770, -, -, w284669, w987550, -,
      w532858, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, w909750, -, w285823, -⟩ := hW
  obtain ⟨-, -, -, -, -, w173085, -, -, -, w120149, -, -, w434646, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ w820612 _ hrep hint hk w527694 w034648 hT
  obtain ⟨w186242, w021917⟩ := w527694
  intro δ μ m'
  have h1 := w434646 S Z (fun P E => S.ζ P E a) y e p m hrep (w120149 S a).1 w820612
  have h2 := w845738 F S s T w034648 w021917 hT
  obtain ⟨B, hB, w926297⟩ := w909750 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP w982678 E' w745764 => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨w421677, hnd, hinj, -, w418967⟩ := w926297 P hP w982678
    obtain ⟨E, hE, rfl⟩ := w987550 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (w568988 P n s.2 hnd) w745764
    have hc := v537254 w284669 w350770 w532858 hCA F S s a e p P hP hn hαγ hk w186242 hint w421677 hnd hinj
        w418967 E hE
    dsimp only at hc
    show dist (A.w420401 P ((k : ℝ≥0)⁻¹ • F.v892529 s)) _ ≤ _
    rw [v746865.w817772]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨w421677, hnd, hinj, -, w418967⟩, E, hE⟩ :=
      w285823 S _ _ (w909750 S _ _ _ _ ⟨B, hB', w926297⟩ hF) hcard
    have hc := v537254 w284669 w350770 w532858 hCA F S s a e p P hP hn hαγ hk w186242 hint w421677 hnd hinj
        w418967 E hE
    dsimp only at hc
    obtain ⟨c1, -, w915672⟩ := hc
    have w845739 := (w284669 _ Z E (p - π') α γ s.2 s.1 hE hαγ (w568988 P n s.2 hnd)).1
    obtain ⟨w056248, w739009⟩ : ∃ w056248, w056248 = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← w739009] at w845739 c1
    have hr : w225675 (S.ζ P E a) = w113447 S a 0 := (w173085 S P E a a hP hE.1).2.1
    have hrs := (w173085 S P _ a a hP w845739).2.1
    have w850081 := (S.w870895 P hP).mean _ a w845739
    have hip := w560912.w401340 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.w420401 P (F.v892529 s))
        (S.ζ P w056248 a)
    rw [w850081, mul_zero, sub_zero] at hip
    have e2 : w225675 (A.w420401 P (F.v892529 s)).w219048 = w225675 (F.v892529 s).w219048 := by
      rw [← w080701.Lift.w767305, v746865.w466093]
    rw [hr] at c1 w915672
    refine ⟨c1.trans ?_, (w560912.w257955 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((w248048 _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (w560912.w257955 (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (w603083 _)
    · rw [← v746865.w466093 P (F.v892529 s)]
      exact w915672

end w439130.E.v902892.w727035.w236067
