import P.M05272
import P.M89270
import P.M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.Ab.H
open Matrix Complex w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 v413262 w134706)
open w964983 (v930430)
open w810138 (w300491 v460876)
section
variable {g : ℕ} (M N b c p : ℕ) (q : ℚ) (D : w063846) (l : w427199 D.n ℚ) (r : Fin D.n → v460876 g ℚ) (τ : w295602 D.n ℝ → w300491 g) (𝒥 : w295602 D.n ℝ → ℂ)
  (Γ : Subgroup (w473129 D.n)) (X : ℕ)
variable {M N b c p q D l r τ 𝒥 Γ X}
end
theorem w694938 (w492612 : w678076) (w377887 : w594621) (w368667 : w574274) {D₀ H₀ : w063846} {t₀ φ₀ c₀} (s₀ : v699051 D₀) (i₀ : D₀.v463352 D₀ t₀) (q₀ : t₀ * t₀ = 1)
    (u₀ : w651324 D₀ t₀ H₀ φ₀ c₀) (n : ℕ) : w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 (w399838.w930260.w943200 n))))) (w399838.w930260.v836415 65) w399838.w930260.w943200 fun (q' : ℚ) => w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 (w399838.w930260.w943200 n))))) (w399838.w930260.v836415 65) w399838.w930260.w943200 fun (p : ℕ) => w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 (w399838.w930260.w943200 n))))) (w399838.w930260.v836415 65) w399838.w930260.w943200 fun (p' : ℕ) => 0 < p ∧ 0 < p' ∧ ∀ g q c, w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 g).v873474 ((w399838.w930260.w943200 q).v873474 (w399838.w930260.w943200 c)))))))) (w399838.w930260.v836415 66) w399838.w930260.w943200 fun e => ∀ M N b a D ι X t α l l₀ r τ 𝒥 Γ,
      v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι (fun _ => t₀) (fun _ => t) → w300119 D X α → l * α = α * t → l₀ = l ∨ l₀ = 1 →
      v364617 (g := g) M N b c (p * a) q D l₀ r τ 𝒥 Γ X → ∃ H φ ι' r' w864376 Γ', w651324 D l H φ (w039537 (α * ι) c₀) ∧ w921278 1 φ ∧
        φ * ι' = α * ι * φ₀ ∧ H.n ≤ n ∧ X ≤ (X + 2) ^ e ∧ w748115 H₀ H ι' ((X + 2) ^ e) ((X + 2) ^ e) ∧ (D.v463352 D l ∧ l * l = 1) ∧
        v364617 M N b e (p' * a) (q * q') H 1 r' (fun x => τ (w039537 φ x + w039537 (α * ι) c₀)) w864376 Γ' ((X + 2) ^ e) ∧
        (∀ γ ∈ Γ, w277309 γ * l = l * w277309 γ → ∃ γ' ∈ Γ', ∀ y, w039537 φ (v089970 γ' y) + w039537 (α * ι) c₀ = v089970 γ (w039537 φ y + w039537 (α * ι) c₀)) ∧
        ∀ k c₂, w328365 H (fun x => τ (w039537 φ x + w039537 (α * ι) c₀)) M (N * (p' * a)) (N * b) (w864376 ^ N) Γ' ((X + 2) ^ e) c₂ 1 k →
          w328365 D τ M (N * (p * a)) (N * b) (𝒥 ^ N) Γ X ((e + 2) * c₂) l k := by
  obtain ⟨c₁, q', w492612⟩ := w492612 D₀ t₀ H₀ φ₀ c₀ s₀ i₀ q₀ u₀ n
  obtain ⟨p, p', p0, p1, w377887⟩ := w377887 n q'
  refine ⟨q', p, p', p0, p1, fun g q c => ?_⟩
  obtain ⟨c₃, w368667⟩ := w368667 q' n g q
  have : w399838.w930260.w488775 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 g).v873474 ((w399838.w930260.w943200 q).v873474 (w399838.w930260.w943200 c)))))))) (w399838.w930260.w943200 c₁) (w399838.w930260.v836415 65) := ⟨w399838.w930260.w588642.le⟩
  have : w399838.w930260.w488775 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 g).v873474 ((w399838.w930260.w943200 q).v873474 (w399838.w930260.w943200 c)))))))) (w399838.w930260.w943200 c₃) (w399838.w930260.v836415 65) := ⟨w399838.w930260.w588642.le⟩
  obtain ⟨e, he⟩ := w399838.w930260.w224045 (P := fun e => ∀ X : ℕ, X + (X * 3 + 2) ^ c₁ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c₃ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using w073506 (.X + (.X * 3 + 2) ^ c₁ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c₃ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c))
  simp only [mul_comm _ 3] at he
  refine ⟨e, fun M N b a D ι X t α l l₀ r τ 𝒥 Γ s w807418 w910061 ex ia la w446746 o => ?_⟩
  obtain ⟨H, φ, ι', u, d1, e1, w756057, kl, w281353, w079641, dl, lv, sp⟩ := w492612 D ι X t X α l s w807418 w910061 ex ia la
  obtain ⟨Γ', w517423, g1, g2⟩ := lv Γ X o.lv
  obtain ⟨hl, j, w874362, w804628, hj⟩ := w377887 D H l φ _ w807418 s w281353 w079641 u kl
  generalize w039537 (α * ι) c₀ = z at *
  obtain ⟨ψ, w136914⟩ := w978337 u
  have fx : ∀ y ∈ H.X, w039537 φ y + z ∈ w409063 D (w093127 l) := fun y m => u.w373349.le ⟨y, m, rfl⟩
  obtain ⟨w085608, cm⟩ : w409063 D (w093127 l) ⊆ w409063 D (w093127 l₀) ∧ ∀ γ, w277309 γ * l = l * w277309 γ → w277309 γ * l₀ = l₀ * w277309 γ := by
    rcases w446746 with rfl | rfl
    exacts [⟨subset_rfl, fun _ => id⟩, ⟨fun _ m => w035235.ge m.1, fun _ _ => by rw [mul_one, one_mul]⟩]
  have w271445 : ∀ y ∈ H.X, j y ≠ 0 := fun y m k => (pow_pos (w668820 w172982 w337615 (fx y m).1) p).ne (by rw [← (hj y m).1, k]; simp)
  have ac : ∀ γ ∈ Γ, ∀ γ', w277309 γ * φ = φ * w277309 γ' → w277309 γ * l = l * w277309 γ → ∀ y, w039537 φ (v089970 γ' y) + z = v089970 γ (w039537 φ y + z) :=
    fun γ m γ' a b y => by
      obtain ⟨_, -, k⟩ := g1 γ m b
      rw [← w590317, ← w528135, ← a, w528135, w590317, v089970, v089970, mulVec_add]
      exact congrArg _ k.symm
  have hX := he X
  have m1 : (X + X + 2) ^ c₁ ≤ (3 * X + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have w210497 : ∀ y i, w514042 H (fun x => τ (w039537 φ x + z)) M (N * b) ((fun y => 𝒥 (w039537 φ y + z) * j y ^ a) ^ N) y i =
      j y ^ (a * N) * w514042 D τ M (N * b) (𝒥 ^ N) (w039537 φ y + z) i := fun y i => by simp only [w514042, Pi.pow_apply]; ring
  have co : ∀ γ ∈ Γ, ∀ γ', w277309 γ * φ = φ * w277309 γ' → w277309 γ * l = l * w277309 γ → ∀ y ∈ H.X, ∀ k,
      j (v089970 γ' y) ^ (a * N * k) * D.w825404 (v930430 D γ) (w039537 φ y + z) ^ (N * (p * a) * k) =
        H.w825404 (v930430 H γ') y ^ (N * (p' * a) * k) * j y ^ (a * N * k) := fun γ m γ' a b y v k => by
    rw [mul_comm N, mul_comm N, mul_assoc p, mul_assoc p, mul_assoc p', mul_assoc p', pow_mul _ p, pow_mul _ p', ← mul_pow, ← mul_pow,
      (hj y v).2 γ (o.lv.1 m) γ' a b]
  refine ⟨H, φ, ι', _, fun y => 𝒥 (w039537 φ y + z) * j y ^ a, Γ', u, d1, e1, u.hom.2.1.ge.trans ((rank_le_height φ).trans w807418), by omega,
    w651009 w756057 (by omega), ⟨w281353, w079641⟩, ⟨w917971 (w368667 D l₀ r τ (X + (3 * X + 2) ^ c₁) w807418 s (w651009 w910061 (by omega)).2.2.2.2.1
      (w917971 o.w321856 (by omega)) l H φ z w085608 w281353 w079641 (w278755 dl (by omega)) u d1 kl) (by omega),
      ⟨w772980 ((hl _).2 ⟨𝒥, o.w962180.1, fun _ _ => rfl⟩) w874362.1 a, o.w962180.2.imp fun C k => ⟨k.1, fun y m => ?_⟩⟩,
      ⟨w517423.1, w517423.2.1, w517423.2.2.trans ((Nat.pow_le_pow_left (by omega) _).trans (show (3 * X + 2) ^ c₁ ≤ _ by omega))⟩,
      fun γ' m _ T y _ v => ?_⟩, fun γ m b => ?_, fun k c₂ ⟨m, w802905, F, ⟨f1, f2⟩, w207706⟩ => ?_⟩
  · rw [← k.2 _ (w085608 (fx y m.1)), pow_mul, pow_mul, ← (hj y m.1).1, norm_mul, norm_pow]; ring
  · obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
    have := co γ m' γ' a1 a2 y v.1.1 1
    simp only [mul_one] at this
    refine w675059 (o.fr γ m' (cm γ a2) _ _ (w085608 (fx y v.1.1)).2 ((sp y v.1.1 T).1 v)) ?_
      (pow_ne_zero (a * N) (w271445 _ (w893910 (v905798 (w517423.1 m)) v.1.1))) one_ne_zero ?_
    · have h1 := he (X + T)
      have h2 : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ (X + T + (3 * (X + T) + 2) ^ c₁ + 2) ^ c := by gcongr <;> omega
      have h3 : (X + T + 2) ^ e ≤ ((X + 2) ^ e + T + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast (by omega : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ ((X + 2) ^ e + T + 2) ^ e)
    rintro (i | i)
    · rw [Sum.elim_inl, Sum.elim_inl, w210497, ac γ m' γ' a1 a2, one_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, w210497, one_mul, ← mul_assoc (j _ ^ _), this, mul_assoc (H.w825404 _ _ ^ _)]
  · obtain ⟨γ', a, -⟩ := g1 γ m b
    exact ⟨γ', (g2 γ').2 ⟨γ, m, a, b⟩, ac γ m γ' a b⟩
  have w := fun y m => pow_ne_zero (a * N * k) (w271445 y m)
  have w457948 := fun i => (w902096 H).mul_mem (w484330.1 (f1 i)).1 ((w902096 H).pow_mem w804628 (a * N * k))
  choose G w979360 G2 using fun i => (hl _).1 (w457948 i).1
  have w792351 : ∀ i, ∀ y ∈ H.X, F y i = j y ^ (a * N * k) * G i (w039537 φ y + z) := fun i y m => by
    rw [← G2 i y m, Pi.mul_apply, Pi.pow_apply, inv_pow, mul_comm (F y i), mul_inv_cancel_left₀ (w y m)]
  refine ⟨m, w802905.trans (by exact_mod_cast v115716 (t := X + k) (Nat.pow_le_pow_left (by omega) e) (Nat.zero_le _) (by omega) le_rfl),
    fun x i => G i x, ⟨fun i => ⟨⟨w979360 i, ?_⟩, fun γ m b => ?_⟩, fun f h => ?_⟩, fun T x v v' => ?_⟩
  · obtain ⟨-, C, J, h⟩ := w457948 i
    obtain ⟨C', h'⟩ := w255389 ψ (-w039537 ψ z) C J
    refine ⟨C', J, u.w373349 ▸ Set.forall_mem_image.2 fun y m => ?_⟩
    exact ((congrArg norm (G2 i y m)).ge.trans (h y m)).trans ((congrArg (fun x => C * (1 + ‖x‖) ^ J) (w136914 y)).ge.trans (h' _))
  · obtain ⟨γ', a1, -⟩ := g1 γ m b
    have m' := (g2 γ').2 ⟨γ, m, a1, b⟩
    refine u.w373349 ▸ Set.forall_mem_image.2 fun y v => mul_left_cancel₀ (w _ (w893910 (v905798 (w517423.1 m')) v)) ?_
    rw [← ac γ m γ' a1 b, ← w792351 i _ (w893910 (v905798 (w517423.1 m')) v), ← mul_assoc, co γ m γ' a1 b y v, mul_assoc, ← w792351 i y v]
    exact (w484330.1 (f1 i)).2 γ' m' y v
  · obtain ⟨⟨h1, C, J, h2⟩, h3⟩ := h
    obtain ⟨C', h'⟩ := w255389 φ z C J
    obtain ⟨β, hβ⟩ := f2 (fun y => j y ^ (a * N * k) * f (w039537 φ y + z)) (w484330.2 ⟨(w902096 H).mul_mem ((w902096 H).pow_mem w874362 _)
      ⟨(hl _).2 ⟨f, h1, fun _ _ => rfl⟩, C', J, fun y m => (h2 _ (fx y m)).trans (h' y)⟩, fun γ' m y v => by
        obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
        rw [ac γ m' γ' a1 a2, h3 γ m' a2 _ (fx y v), ← mul_assoc, co γ m' γ' a1 a2 y v, mul_assoc]⟩)
    refine ⟨β, u.w373349 ▸ Set.forall_mem_image.2 fun y m => mul_left_cancel₀ (w y m) ((hβ y (w035235.ge m)).trans ?_)⟩
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact congrArg _ (funext fun i => w792351 i y m)
  obtain ⟨y, m, rfl⟩ := u.w373349.ge ⟨v'.1.1, v⟩
  refine w675059 (w207706 _ y (w481604 y) ((sp y m T).2 v')) ?_ one_ne_zero (w y m) ?_
  · have h1 := he (X + T + k)
    have h2 : (X + X + T + 2) ^ c₁ ≤ (3 * (X + T + k) + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast v115716 (t := X + T + k) (Nat.pow_le_pow_left (by omega) e) (show (X + X + T + 2) ^ c₁ ≤ _ by omega) (by omega) le_rfl
  rintro (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, w210497, mul_pow, ← pow_mul, one_mul]
  · exact (one_mul _).trans (w792351 i y m)
end w581521.w569026.Ab.H
