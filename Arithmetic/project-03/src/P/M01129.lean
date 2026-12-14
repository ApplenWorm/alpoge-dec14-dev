import P.M81176
import P.M48566
import P.M58505

namespace w814108

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 NumberField

def w032286 (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

theorem w391618 {K M : w870640} [NumberField K] [NumberField M] {A : w807688.w589644 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : w807688.dim A ≤ n) (hR : R ≠ 0) (w201026 : R ≤ n) (w339597 : 8 ∣ R)
    {S : Finset (w807688.w793557 K)} (good : ∀ w ∉ S, w807688.w966096 A w) {e ε} {X : Ab M e ε (Fin (w807688.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : w265173 (A := w321856 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : v419327 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : v790910.w207321 (w321856 A), (8 * m) • P = 0 → γ • P = P) → w925012 ε π φ γ) :
    ∃ (L : w870640) (_ : NumberField L) (y : w595962.w644027 g R L), y.Ω = W ∧ finrank ℚ L ≤ w032286 n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ w807688.w385141 w (w032286 n).factorial → ∀ γ, w807688.w827422 w γ → ∀ x ∈ L, γ.1 x = x := by
  have hε := X.w457948.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have w313712 : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_div_charZero w339597]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have w815254 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, w273849, w816915⟩ := w512005 (K := K) hN w313712
  have w376869 : 8 * m ≠ 0 := by omega
  have fin := w209888.w115726 w123946.v490912 (w321856 A) w376869
  obtain ⟨K₂, _, le₂, w468718, w660804⟩ := w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 (w321856 A))).comp (w217432.v163401 le₁)) fin
    ((w123946.v490912 _ (w321856 A) _ w376869).2.le.trans ((Nat.pow_le_pow_right w376869.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := w144128 z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((w660804 (w217432.v163401 le₂ γ)).1 γ.2)
  obtain ⟨L, _, w514597, w982306, w262473⟩ := w235671 Y.Φ (w634685 hN).1 (((w634685 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left w815254 _)) (Y.w691979.cont _ hN)
  have mem (b : w529675 (Fin g) R) : Y.θ (w837989 b) ∈ L := w985020 fun γ =>
    w309150 Y.w691979 (g := w217432.v163401 w514597 γ) hR ((w262473 _).1 γ.2) (w938414.w454351 hR b)
  have deg : finrank ℚ L ≤ w032286 n := (w982306.trans (Nat.mul_le_mul_left _ (w468718.trans
    (Nat.mul_le_mul_left _ (w273849.trans (Nat.mul_le_mul hK w815254)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ w032286 n := Nat.le_add_left n _
  generalize w032286 n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, w514597 (le₂ hζ)⟩, (hε _).trans (by simp)⟩, Y.c, (w335630 Y.w457948 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans w514597, fun w hw hf γ h => ?_⟩
  · rw [w595962.w071700, show v749107 b = v382633 (w837989 b) by ext <;> simp [v749107, v382633, w837989], Y.w457948.w456816]
    rfl
  obtain ⟨F, h⟩ := h
  let E : v200799 w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have w619423 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.w093269 _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have w718960 := w619423 hR w201026
  have w237598 : ¬ E.p ∣ 2 * R ^ 2 := fun c => w718960 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) w339597)) hp.dvd_of_dvd_pow)
  have w672845 {a : ℕ} (c : w385141 w a) : E.p ∣ a := Int.natCast_dvd_natCast.1 ((E.w093269 _).1 c)
  have w560527 (a : ℕ) (P : v790910.w207321 (w321856 A)) (c : ¬ E.p ∣ a) : a • P = 0 → (⟨γ.1, γ.2⟩ : v419327 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt w672845 c)
  have h₁ := w816915 γ (v297605.w250224 E (mt w672845 w237598) h w313712)
  have h₂ := (w660804 ⟨γ.1, h₁⟩).2 fun P => w560527 _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => w718960 (c.trans w339597)) (w619423 hm hmn)
  exact (w262473 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp w560527 _ w237598)

theorem w360514 {K M : w870640} [NumberField K] [NumberField M] {A : w807688.w589644 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : w807688.dim A ≤ n) (hR : R ≠ 0) (w201026 : R ≤ n) (w339597 : 8 ∣ R)
    {S : Finset (w807688.w793557 K)} (good : ∀ w ∉ S, w807688.w966096 A w) {e ε} {X : Ab M e ε (Fin (w807688.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : w265173 (A := w321856 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : v419327 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : v790910.w207321 (w321856 A), (8 * m) • P = 0 → γ • P = P) → w925012 ε π φ γ) :
    ∃ (L : w870640) (_ : NumberField L) (y : w595962.w644027 g R L), y.Ω = W ∧ finrank ℚ L ≤ w032286 n ∧
      Real.log |(discr L : ℝ)| ≤ w352827 (w032286 n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ := w391618 hK hA hR w201026 w339597 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, w334835 h₂ S h₃⟩

end w814108
