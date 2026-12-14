import P.M45289
import P.M77817

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial NumberField Module
open w341306 (v489348 v074912)
open w341306.w618655 (w236842 w899759)
open w341306.w651187 (w133788)

namespace w793991
theorem v728589 {m u Z : ℝ} (u1 : 1 ≤ u) (w970999 : 1 ≤ Z) (e : u ^ 2 = m + 1) (l : m ≤ Z * u) : u ≤ (2 : ℕ) * Z := by
  have : u ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
  push_cast
  linarith

theorem w883369 {c r c₀ : ℕ} {X H : ℝ} (l : r ≤ c₀) (w214124 : 0 ≤ X) (H1 : 1 ≤ H) : w236842 c r (X * H) ≤ w236842 c r X * H ^ (2 * c₀) ^ c := by
  rw [w236842, w236842, ← mul_assoc, mul_pow (2 * X)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) c)) (by positivity)

theorem v537254 (o : v119115) (w283160 : w899759) {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : w572068 s N K} (hF : w371974 n d a b F)
    {r σ q c₁ c₂ cm c₆ M c : ℕ} {w229224 : ℕ → ℕ} {Δ : ℝ} (r1 : 1 ≤ r) (w204937 : r ≤ σ) (a2 : 1 ≤ Δ) (hM : 0 < M) (q0 : 0 < q)
    (hG : w932892 M fun O => w279385 n d a b O F)
    (hq : ∀ F' : w572068 s N K, w371974 n d a b F' → w932892 q fun O => w279385 n d a b O F' → w966096 (N - (n + 1)) d O F')
    (w911673 : ∀ F' : w572068 s N K, w371974 n d a b F' → ∀ H : ℝ, 1 ≤ H → (∀ α, v074912 H (F'.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c₆ * H ^ c₆ ∧
      ∀ α, v489348 (c₆ * H ^ c₆) ((C ((t : K) ^ ((s + 1) * d)) * F').coeff α))
    (h2 : ∀ F' : w572068 s N K, w371974 n d a b F' → ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (w932892 M fun O => w966096 (N - (n + 1)) d O F') →
      (∀ α, v074912 H (F'.coeff α)) → ∃ c₀ ≤ c₂, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ (2 * (2 * c₀) ^ w229224 c₀) →
        w216535 (c₀ * r) (w236842 c₂ r (M * Δ) * H') F')
    (h1 : ∀ c₀, σ ≤ c₀ → ∀ H : ℝ, 1 ≤ H → w216535 (c₀ * r) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ w236842 c₁ r Δ ∧
      w956267 (M * t) 1 g ∧ ∀ α, v074912 (w236842 (w229224 c₀) r (M * Δ * H)) ((w547636 g.val F).coeff α))
    (hm : ∀ c ≤ c₂, w229224 c ≤ cm) (hc : 2 * c₆ + 2 * cm + 2 * c₂ + q + c₁ + 11 ≤ c) :
    ∃ g : GL (Fin N) K, ∀ α, v489348 (w236842 c r (M * Δ)) ((w547636 g.val F).coeff α) := by
  have w841755 := o.w547636
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have l1 : ∀ c (H : ℝ), 1 ≤ H → H ≤ w236842 c r H := fun c H h => (w283160 c 0 r r 0 H H r1 h).1
  have w079641 : ∀ k : ℕ, (k : ℝ) ≤ w236842 k r (M * Δ) := fun k => (w283160 0 0 r r k _ 1 r1 hX).2.1
  have w166225 : ∀ {c c' : ℕ} {H H' : ℝ}, 1 ≤ H → c ≤ c' → H ≤ H' → w236842 c r H ≤ w236842 c' r H' := fun h l l' => (w283160 _ _ r r 0 _ _ r1 h).2.2.1 l le_rfl l'
  have w971503 : ∀ c, 1 ≤ w236842 c r (M * Δ) := fun c => hX.trans (l1 c _ hX)
  have w222759 : ∀ {c c' : ℕ} {x y : ℝ}, 0 ≤ y → x ≤ w236842 c r (M * Δ) → y ≤ w236842 c' r (M * Δ) → x * y ≤ w236842 (c + c' + 1) r (M * Δ) := fun w253539 h h' =>
    (mul_le_mul h h' w253539 (zero_le_one.trans (w971503 _))).trans (w283160 _ _ r r 0 _ 1 r1 hX).2.2.2.1
  have cp : ∀ {c c' c'' : ℕ} {x : ℝ}, 1 ≤ x → x ≤ w236842 c' r (M * Δ) → c ≤ c'' → w236842 c r x ≤ w236842 (c'' * (1 + 1) + c' + 1) r (M * Δ) := fun x1 h l =>
    (w166225 x1 l h).trans ((w283160 _ _ r r 1 _ 1 r1 hX).2.2.2.2.2.2.1 (one_mul r).ge).1
  have w857491 : ∀ (c k : ℕ), w236842 c r (M * Δ) ^ k ≤ w236842 (c + k) r (M * Δ) := fun c k => (w283160 c 0 r r k _ 1 r1 hX).2.2.2.2.1
  obtain ⟨m, ⟨g, t, t0, t1, w583643, sz⟩, w544947⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ w236842 c₁ r Δ ∧ w956267 (M * t) 1 g ∧ ∀ α, v074912 (m + 1 : ℕ) ((w547636 g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := w649674.all (w547636 (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, Nat.cast_one.trans_le (a2.trans (l1 _ _ a2)), fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : w371974 n d a b (w547636 g.val F) := (((o.w149801 s N n d a b K F).1 hF).1 g).1
  have m1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  obtain ⟨c₀, w702372, w796452, h2⟩ := h2 _ hF' (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) m1 (fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := w133788 O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := w583643 O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.w043282 s N n d a b K O F hF.w248965).2.2 (hG O (w133788 O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq _ hF' O v1 f) sz
  obtain ⟨H, H1, w239445⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * (2 * c₀) ^ w229224 c₀) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow m1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega)))⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 w239445.ge
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have w747348 : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ w236842 (q + c₁ + 1 + 0 + 1) r (M * Δ) :=
    (show ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) by push_cast; ring).trans_le (w222759 (c := q + c₁ + 1) (c' := 0) (zero_le_one.trans hX)
      (w222759 t.cast_nonneg (w079641 q) (t1.trans (w166225 a2 le_rfl (le_mul_of_one_le_left (zero_le_one.trans a2) a1)))) (l1 0 _ hX))
  have w583709 : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  obtain ⟨e, he, w916073⟩ : ∃ e, e = 2 * c₂ + q + c₁ + 3 ∧ w236842 c₂ r (((q * (M * t) : ℕ) : ℝ) * Δ) ≤ w236842 e r (M * Δ) :=
    ⟨_, by omega, cp (c'' := c₂) w583709 w747348 le_rfl⟩
  obtain ⟨g', t', u0, u1, w595825, sz'⟩ := h1 c₀ w796452 (w236842 e r (M * Δ) * H) (one_le_mul_of_one_le_of_one_le (w971503 e) H1)
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((w841755 s N K F).2.2.2.2.2.1 L _).1, (w841755 s N L _).2.1] at this
      exact w649674.mono this (mul_le_mul_of_nonneg_right w916073 H0)⟩
  have w497214 : 1 ≤ M * Δ * w236842 e r (M * Δ) := one_le_mul_of_one_le_of_one_le hX (w971503 e)
  have w780697 : 1 ≤ H ^ (2 * c₀) ^ w229224 c₀ := one_le_pow₀ H1
  obtain ⟨z, hz, w352017⟩ : ∃ z, z = 2 * cm + e + 2 ∧ w236842 (w229224 c₀) r (M * Δ * (w236842 e r (M * Δ) * H)) ≤ w236842 z r (M * Δ) * H ^ (2 * c₀) ^ w229224 c₀ := by
    refine ⟨cm * (1 + 1) + (0 + e + 1) + 1, by omega, ?_⟩
    rw [← mul_assoc]
    exact (w883369 (w204937.trans w796452) (zero_le_one.trans w497214) H1).trans (mul_le_mul_of_nonneg_right
      (cp w497214 (w222759 (zero_le_one.trans (w971503 e)) (l1 0 _ hX) le_rfl) (hm _ w702372)) (zero_le_one.trans w780697))
  rw [mul_comm 2, pow_mul] at w239445
  generalize H ^ (2 * c₀) ^ w229224 c₀ = u at w239445 w780697 w352017
  have le : (m : ℝ) ≤ w236842 z r (M * Δ) * u := (Nat.le_floor_iff (mul_nonneg (zero_le_one.trans (w971503 z)) (zero_le_one.trans w780697))).1 (not_lt.1 (w544947 _
    ⟨g', t', u0, u1, w595825, fun α => w649674.mono (sz' α) (w352017.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ w236842 (2 + z + 1 + 2) r (M * Δ) := w239445.ge.trans ((pow_le_pow_left₀ (zero_le_one.trans w780697)
    ((v728589 w780697 (w971503 z) (w239445.trans (Nat.cast_succ m)) le).trans (w222759 (zero_le_one.trans (w971503 z)) (w079641 2) le_rfl)) 2).trans (w857491 _ 2))
  obtain ⟨w, w579066, -, hT⟩ := w911673 _ hF' _ (w971503 _) fun α => w649674.mono (sz α) fin
  have w247127 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 w579066.ne'
  rw [← ((w841755 s N K _).2.2.2.1 d hF.w248965).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ w247127, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ w247127, one_smul, Units.inv_mul]⟩, fun α => w102184.mono (hT α)
      ((w222759 (pow_nonneg (zero_le_one.trans (w971503 _)) _) (w079641 c₆) (w857491 _ c₆)).trans (w166225 hX (by omega) le_rfl))⟩
end w793991

theorem w383915 : v119115 → w990209 → w552825 → w639657 → w491795 → w759848 → w777514 → w370456 fun b r σ => 0 < b ∧ r ≤ σ := by
  rintro o e w097175 ⟨q, w729349, hq⟩ ⟨c₆, w550517, w911673⟩ ge ⟨c₁, c1, w229224, cr, h1⟩
  have ad := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.w382273 f g).2 a b).1
  have mu := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.w382273 f g).2 a b).2.1
  have two : Computable fun _ : ℕ => 2 := Computable.const 2
  obtain ⟨c₂, c2, h2⟩ := ge (fun c => 2 * (2 * c) ^ w229224 c) (mu two ((e.w382273 _ w229224).2 (mu two Computable.id) cr).2.2.1)
  obtain ⟨g₁, a1, m1, l1⟩ := w097175 c₁ c1
  obtain ⟨w011638, w604354, w566685, lR⟩ := w097175 w229224 cr
  refine ⟨fun σ => 2 * c₆ σ + 2 * w011638 (c₂ σ) + 2 * c₂ σ + q σ + g₁ σ + 11,
    ad (ad (ad (ad (ad (mu two w550517) (mu two (w604354.comp c2))) (mu two c2)) w729349) a1) (Computable.const 11), ?_⟩
  rintro σ s N n d a b K _ _ F l ha hF ⟨hb, w204937⟩ M hM hG
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have : c₁ N ≤ g₁ σ := (l1 N).trans (m1 (by omega))
  exact w793991.v537254 (c₁ := c₁ N) (cm := w011638 (c₂ σ)) o e.w848280 hF finrank_pos w204937 a2 hM (hq σ s N n d a b K F l ha hF).1 hG (fun F' h => (hq σ s N n d a b K F' l ha h).2)
    (fun F' h H H1 => (w911673 σ s N n d a b K F' l ha h H H1).2) (fun F' h => h2 σ s N n d a b K F' l ha h hb w204937)
    (fun c₀ l' H H1 => h1 c₀ s N n d a b K F (l.trans l') ha hF hb M H hM H1 hG) (fun c h => (lR c).trans (w566685 h))
    (Nat.add_le_add_right (Nat.add_le_add_left this _) 11)

end w675311.E
