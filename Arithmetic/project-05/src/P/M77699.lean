import P.M17213
import P.M25363
import P.M31616

section

open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M L : w982096} [NumberField K] [NumberField M] [NumberField L] {A : w667230 K}
    {e : w456366 →+* ℂ}
  {ε : ℚ → w456366} {g l : ℕ} {X : w366926 M e ε (Fin g)}
    {π : w882018 (Fin g) →+ w316265 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)}

theorem w943462.v452872 (z : w943462 X π W φ l) (le : K ≤ L) (f : ∀ γ : w558530 L,
    w895582 ε π φ (v243971 le γ)) :
    ∃ Y : w366926 L e ε n, Y.Ω = W ∧ (∀ γ (a a' : w882018 n),
      (∀ i, v243971 le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, w992508 (fun (γ : w558530 K) (P : w316265 A) => γ • P) m →
        w992508 (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, w457948, law⟩ := z.w451279
  let w : w558530 L →* AddMonoid.End (w316265 A) :=
    (DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 A)).comp (v243971 le)
  let ρ : ι → w882018 n →+ w316265 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w123647 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N w314287
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ w429632 n := z.low
  have up : ∀ a ∈ w429632 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := w576684 w ρ (w429632 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, w269440⟩ := w137061 (r := 2) l z.iso.ne
  have fx : ∀ γ : w558530 L, (∀ (j : ℕ) (P : w316265 A), 2 ^ j • P = 0 →
    v243971 le γ • P = P) →
      ∀ j, w913578 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w264317 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := w269440
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have w691979 : w822855 ε θ Φ := by
    refine w786649 w457948 ⟨fun γ N w314287 => ?_, fun N w314287 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N w314287
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : v892385 n N × ι =>
        w865296 (ρ x.2 (w560311 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := w559830 w314287 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (v243971 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.w774495.w460716.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, w691979, w457948⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : w882018 n ⧸ w429632 n) = x • (p ^ s • a : w882018 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (v243971 le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end w403962.w864268.w552837

end

end

section

open w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w403962.w814108

open Matrix Module NumberField

theorem w391618 {K M : w982096} [NumberField K] [NumberField M]
    {A : w440208 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : w752377 A ≤ n) (hR : R ≠ 0) (w201026 : R ≤ n) (w339597 : 8 ∣ R)
    {S : Finset (w745039 K)} (good : ∀ w ∉ S, w145920 A w) {e ε} {X : w366926 M e ε
      (Fin (w752377 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : w552837.w943462 (A := w552837.w209709 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : w558530 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : w316265 (w552837.w209709 A), (8 * m) • P = 0 → γ • P = P) →
        w552837.w895582 ε π φ γ) :
    ∃ (L : w982096) (_ : NumberField L) (y : w595962.w644027 g R L), y.Ω = W ∧
      finrank ℚ L ≤ w032286 n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ w267244 w (w032286 n).factorial → ∀ γ, w073460 w γ → ∀ x ∈ L,
        γ.1 x = x := by
  have hε := X.w457948.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have w313712 : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, w244397, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, w244397, w244397, ← Complex.exp_nat_mul, Nat.cast_mul,
      Nat.cast_div_charZero w339597]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have w815254 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, w273849, w816915⟩ := w512005 (K := K) hN w313712
  have w376869 : 8 * m ≠ 0 := by omega
  have fin := w693972 w600479
    (w552837.w209709 A) w376869
  obtain ⟨K₂, _, le₂, w468718, w660804⟩ := w235671
    ((DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 (w552837.w209709 A))).comp
      (v243971 le₁)) fin
    ((w600479 _ (w552837.w209709 A) _ w376869).2.le.trans
      ((Nat.pow_le_pow_right w376869.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((w309365 fin).imp fun S k γ => k (v243971 le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := w944022 z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((w660804 (v243971 le₂ γ)).1 γ.2)
  obtain ⟨L, _, w514597, w982306, w262473⟩ :=
    w235671 Y.Φ (w911634 hN).1
    (((w911634 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left w815254 _)) (Y.w691979.cont _ hN)
  have mem (b : v892385 (Fin g) R) : Y.θ (w560311 b) ∈ L :=
    w188045 fun γ =>
    w604087 Y.w691979 (g := v243971 w514597 γ) hR ((w262473 _).1 γ.2)
      (w664965 hR b)
  have deg : finrank ℚ L ≤ w032286 n := (w982306.trans (Nat.mul_le_mul_left _ (w468718.trans
    (Nat.mul_le_mul_left _ (w273849.trans (Nat.mul_le_mul hK w815254)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ w032286 n := Nat.le_add_left n _
  generalize w032286 n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, w514597 (le₂ hζ)⟩, (hε _).trans (by
      simp)⟩, Y.c, (w229436 Y.w457948 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans w514597, fun w hw hf γ h => ?_⟩
  · rw [w595962.w071700, show w680086 b = w940000 (w560311 b) by
      ext <;> simp [w680086, w940000, w560311], Y.w457948.w456816]
    rfl
  obtain ⟨F, h⟩ := h
  let E : w922753 w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have w619423 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.w522751 _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have w718960 := w619423 hR w201026
  have w237598 : ¬ E.p ∣ 2 * R ^ 2 := fun c => w718960 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) w339597)) hp.dvd_of_dvd_pow)
  have w672845 {a : ℕ} (c : w898583 w a) : E.p ∣ a :=
    Int.natCast_dvd_natCast.1 ((E.w522751 _).1 c)
  have w560527 (a : ℕ) (P : w316265 (w552837.w209709 A)) (c : ¬ E.p ∣ a) :
    a • P = 0 → (⟨γ.1, γ.2⟩ : w558530 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt w672845 c)
  have h₁ := w816915 γ (w040510 E (mt w672845 w237598) h w313712)
  have h₂ := (w660804 ⟨γ.1, h₁⟩).2 fun P => w560527 _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => w718960 (c.trans w339597)) (w619423 hm hmn)
  exact (w262473 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp w560527 _ w237598)

theorem w459748 {K M : w982096} [NumberField K] [NumberField M]
    {A : w440208 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : w752377 A ≤ n) (hR : R ≠ 0) (w201026 : R ≤ n) (w339597 : 8 ∣ R)
    {S : Finset (w745039 K)} (good : ∀ w ∉ S, w145920 A w) {e ε} {X : w366926 M e ε
      (Fin (w752377 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : w552837.w943462 (A := w552837.w209709 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : w558530 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : w316265 (w552837.w209709 A), (8 * m) • P = 0 → γ • P = P) →
        w552837.w895582 ε π φ γ) :
    ∃ (L : w982096) (_ : NumberField L) (y : w595962.w644027 g R L), y.Ω = W ∧
      finrank ℚ L ≤ w032286 n ∧
      Real.log |(discr L : ℝ)| ≤ w352827 (w032286 n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ :=
    w391618 hK hA hR w201026 w339597 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, w825794 h₂ S h₃⟩

end w403962.w814108

end
