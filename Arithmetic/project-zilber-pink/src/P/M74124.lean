import P.M91453
import P.M48400

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.Ab
open Matrix Complex w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 v413262 w134706)
open w964983 (v930430 w731612)
open w810138 (w300491 v460876)

def w933418 (g M : ℕ) : Prop := ∀ D₀ n q p b c₁, v699051 D₀ → w524132 D₀ → 0 < b → 0 < p → w801339 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, v699051 D → D.n ≤ n → w748115 D₀ D ι B B → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → d ≤ B →
    v405171 D 1 τ (fun _ => Γ) D.X d → v514832 D τ M p b 𝒥 Γ B c₁ → w328365 D τ M p b 𝒥 Γ B c 1 k
def w611689 (g M : ℕ) : Prop := ∀ q p b c₁, 0 < b → w801339 g M b → w189009 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → v514832 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, w925012 D B' (t i) l → w328365 D τ M p b 𝒥 Γ (B + B') c₁ l k) → w328365 D τ M p b 𝒥 Γ B c 1 k
def w460184 (n g N : ℕ) : Prop := ∀ (D : w063846) l r τ B q (p b : ℕ) 𝒥, D.n ≤ n → v699051 D → w775528 (g := g) D l r τ B q →
  (∃ H φ z, w651324 D l H φ z) → w625294 b p D l τ 𝒥 → w385834 D l τ (N * p) (N * b) (𝒥 ^ N)
variable {D₀ : w063846} {y₀ : w295602 D₀.n ℝ} {t₀ : Fin 2 → w427199 D₀.n ℚ} (W : w534253 D₀ t₀)
def w350125 {g : ℕ} {D : w063846} (i : Fin 2) (α : Matrix (Fin D.n) (Fin D₀.n) ℚ) (l : w427199 D.n ℚ) (τ : w295602 D.n ℝ → w300491 g) (X c : ℕ) : Prop :=
  ∀ H φ ι' s B' j l', w651324 D l H φ (w039537 α (W.c i)) → w921278 1 φ → φ * ι' = α * W.φ i → w748115 (W.H i) H ι' B' B' → w213904 H ι' (W.s i) s →
    w925012 H B' (s j) l' → ∃ d ≤ (X + B' + 2) ^ c, v405171 D l τ D.w499190 ((fun x => w039537 φ x + w039537 α (W.c i)) '' w409063 H (w093127 l')) d

variable (w492612 : w570388) (w377887 : w894958) (w368667 : w086133) (C : v468098 D₀ y₀ t₀) (n : ℕ)
include w492612 w377887 w368667 C
theorem v122109 (i : Fin 2) : ∃ π > 0, ∀ g M N q a b c, w933418 g M → w611689 g M → w460184 n g N → 0 < N → 0 < a → 0 < b → w801339 g M (N * b) → ∃ e,
    ∀ D ι X (t : Fin 2 → _) α l r τ 𝒥 M' k, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι t₀ t → w300119 D X α → l * α = α * t i → 0 < M' →
      M' ≤ X → v364617 (g := g) M N b c (π * a) q D l r τ 𝒥 (D.w499190 M') X → w350125 W i (α * ι) l τ X c →
        w328365 D τ M (N * (π * a)) (N * b) (𝒥 ^ N) (D.w499190 M') X e l k := by
  obtain ⟨u₀, C', u₁⟩ := W.ok i
  obtain ⟨q₁, p₁, p₁', w802905, w538570, d1⟩ := v105279 w492612 w377887 w368667 C.w996675.1 (C.inv i).1 (C.inv i).2.1 u₀ n
  choose H₀ φ₀ z₀ u₁ using u₁
  choose q₂ p₂ p₂' w179563 w413218 d2 using fun j => v105279 w492612 w377887 w368667 C'.w996675.1 (C'.inv j).1 (C'.inv j).2.1 (u₁ j) n
  have pp := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => w179563 j
  refine ⟨p₁ * ∏ j, p₂ j, mul_pos w802905 pp, fun g M N q a b c w457948 w857745 w654577 w314287 a0 w277002 w841755 => ?_⟩
  choose a₂ w986238 using fun j => (((Finset.dvd_prod_of_mem p₂ (Finset.mem_univ j)).mul_right a).mul_left p₁')
  have a1 : ∀ j, 0 < a₂ j := fun j => Nat.pos_of_mul_pos_left (w986238 j ▸ mul_pos w538570 (mul_pos pp a0))
  obtain ⟨e₁, d1⟩ := d1 g q c
  choose e₂ d2 using fun j => d2 j g (q * q₁) e₁
  choose m w457948 using fun j => w457948 (H₀ j) n (q * q₁ * q₂ j) (N * (p₂' j * a₂ j)) (N * b) (e₂ j) (u₁ j).hom.1 (w641148 C'.w996675.1 C'.w996675.2.1 (u₁ j))
    (mul_pos w314287 w277002) (mul_pos w314287 (mul_pos (w413218 j) (a1 j))) w841755
  obtain ⟨v, w573381⟩ := w073506 (.X + (2 * .X + 2) ^ c * .X)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at w573381
  obtain ⟨e₃, _, -, w857745⟩ := w857745 (q * q₁) (N * (p₁' * ((∏ j, p₂ j) * a))) (N * b) (e₁ + ∑ j, (v + 2) * ((e₂ j + 2) * m j)) (mul_pos w314287 w277002)
    w841755 _ _ _ C' n
  refine ⟨(e₁ + 2) * e₃, fun D ι X t α l r τ 𝒥 M' k s w807418 w910061 ex ia la M0 MX o w302158 => ?_⟩
  rw [mul_assoc p₁] at o ⊢
  obtain ⟨H, φ, ι', r', w864376, Γ', u, f1, f2, hn, x1, w756057, -, o', g1, up⟩ :=
    d1 M N b _ D ι X _ α l l r τ 𝒥 _ s w807418 w910061 (fun _ => ex i) ia la (.inl rfl) o
  generalize (X + 2) ^ e₁ = Y at *
  obtain ⟨t', ex'⟩ := w287569 _ H ι' _ _ (W.s i) C'.w996675.1 u.hom.1 w756057 fun j => (C'.inv j).2.2.1
  refine up k e₃ (w857745 H ι' Y t' u.hom.1 hn w756057 ex' r' _ _ Γ' k o'.w321856 (w654577 H 1 r' _ _ _ _ _ _ hn u.hom.1 o'.w321856 ⟨_, _, _, w451419 u.hom.1⟩ o'.w962180)
    o'.lv (o'.mono le_rfl (Nat.le_add_right _ _)).w676138 fun j B l' w384715 => ?_)
  obtain ⟨d, dl, d0, w302158⟩ := w302158 H φ ι' t' (Y + B) j l' u f1 f2 (w651009 w756057 (by omega)) ex' (w921753 w384715 (by omega))
  have h1 := w573381 (Y + B)
  have h2 : d * M' ≤ (2 * (Y + B) + 2) ^ c * (Y + B) := Nat.mul_le_mul (dl.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  obtain ⟨α', w338407, la'⟩ := w921753 w384715 (show B ≤ (Y + B + 2) ^ v by omega)
  rw [w986238 j] at o' ⊢
  obtain ⟨G, χ, ι₂, r₂, w813596, Γ₂, w, -, -, w902116, w838305, w167458, w281353, o₂, g2, w140479⟩ := d2 j M N b _ H ι' _ _ α' l' 1 r' _ w864376 Γ' u.hom.1 hn
    (w651009 w756057 (by omega)) (fun _ => ex' j) w338407 la' (.inr rfl) (o'.mono (by omega) le_rfl)
  refine w527571 (w140479 k _ (w457948 j G ι₂ r₂ _ _ _ Γ₂ (d * M') k w.hom.1 w902116 w167458 o₂.w321856 (w654577 G 1 r₂ _ _ _ _ _ _ w902116 w.hom.1 o₂.w321856
    ⟨_, _, _, w451419 w.hom.1⟩ o₂.w962180) o₂.lv (by omega) ⟨mul_pos d0 M0, fun K K0 w513889 x hx x' hx' δ cg e => ?_⟩ o₂.w676138)) le_rfl
      ((Finset.single_le_sum (f := fun j => (v + 2) * ((e₂ j + 2) * m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _))
  have fx := fun x hx => w.w373349.le ⟨x, hx, rfl⟩
  obtain ⟨γ, m1, c1, a1, a2, a3⟩ := w302158 (M' * K) (mul_pos M0 K0) (w513889.mul_left _) _ ⟨_, fx x hx, rfl⟩ _ ⟨_, fx x' hx', rfl⟩ δ
    (mul_assoc d M' K ▸ cg) e
  obtain ⟨γ', w066881, w747348⟩ := g1 γ (w912113 (dvd_mul_right _ _) m1) c1
  have inj : ∀ {D H : w063846} {l φ z}, w651324 D l H φ z → Function.Injective fun x => w039537 φ x + z := fun u =>
    let ⟨_, k⟩ := w978337 u; Function.LeftInverse.injective (g := fun x => w039537 _ x + _) k
  obtain ⟨γ₂, w894543, w583709⟩ := g2 γ' w066881 (w067924 u.hom.1 w281353.1 w281353.2 (o'.lv.1 w066881) ((inj u).image_injective (by
    rw [← a1, Set.image_image, Set.image_image]; simp only [w747348])) (fx x hx))
  refine ⟨γ₂, w894543, by rw [mul_one, one_mul], (v905798 (o₂.lv.1 w894543)).2, inj w (inj u ?_), fun y hy => ?_⟩
  · exact (congrArg (w039537 φ · + _) (w583709 x)).trans ((w747348 _).trans a2)
  · exact (congrArg τ ((congrArg (w039537 φ · + _) (w583709 y)).trans (w747348 _))).trans (a3 _ (u.w373349.le ⟨_, (fx y hy.1).1, rfl⟩))

theorem gen (cn : w731612) (mu : w224452) (w857745 : w260610) (w110828 : w193751) (w789438 : w775104) (w775860 : w457180) (w456747 : w212028) (w457948 : U.w449764) (inr : w600750)
    (c g : ℕ) (q : ℚ) : ∃ w > 0, ∃ e : ℕ, ∀ η D ι X t B (α : Fin 2 → w427199 D.n ℚ → w427199 D.n ℚ) (r : Fin 2 → w427199 D.n ℚ → Fin D.n → v460876 g ℚ)
      (τ : Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → w300491 g) M k T, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι t₀ t → 0 < M → 3 ∣ M →
      (∀ l T x, (∀ i, w925012 D B (t i) (l i)) → w783655 D (w039537 ι y₀) t η T l x → ∃ φ, w367322 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) →
      (∀ i l, w925012 D B (t i) l → w300119 D B (α i l) ∧ l * α i l = α i l * t i ∧ w775528 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧
        (∀ γ ∈ D.w499190 3, ∀ T y, w039537 l y = y → w739545 D T y → ∃ φ, w367322 ((X + B + T + 2) ^ c) (τ i l y)
          (τ i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y)) φ) ∧ w350125 W i (α i l * ι) l (τ i l) (X + B) c) →
      ∀ β : ℝ, ((X + M + k + B + T + 2 : ℕ) : ℝ) ^ e ≤ β → ∃ F, w889322 D (w039537 ι y₀) t η (D.w499190 M) B T (w * k) β F := by
  choose π w837908 one using v122109 W w492612 w377887 w368667 C n
  obtain ⟨M₀, m0, h⟩ := w258983 (w258983 (mu g) (w456747 g)) (w258983 (w457948 g) (inr g))
  obtain ⟨⟨⟨⟨b₁, w747348, w841755⟩, -⟩, w456747⟩, w457948, inr⟩ := h M₀ m0 dvd_rfl
  obtain ⟨p₀, b₀, p0, w277002, w110828⟩ := w110828 n g q
  obtain ⟨N, w314287, w789438⟩ := w789438 n g
  replace w789438 : w460184 n g N := fun D l r τ B q p b 𝒥 a s h u ⟨v, C, C0, e⟩ => w789438 D l r τ B q p b 𝒥 C a s h v u C0 e
  have pp := mul_pos w747348 (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => w837908 j)
  choose a w986238 using fun j => (((Finset.dvd_prod_of_mem π (Finset.mem_univ j)).mul_left b₁).mul_left p₀)
  replace w841755 : w801339 g M₀ (N * (b₀ * (b₁ * ∏ j, π j))) := fun δ s τ u v w => by
    rw [show N * (b₀ * (b₁ * ∏ j, π j)) = b₁ * (N * b₀ * ∏ j, π j) by ring, ← mul_assoc, pow_mul, w841755 δ s τ u v w, ← pow_mul]
  generalize b₁ * ∏ j, π j = ε at *
  have p1 := mul_pos p0 pp
  obtain ⟨c₁, w775860⟩ := w775860 (N * (p₀ * ε)) (N * (b₀ * ε)) n g q
  obtain ⟨c₂, w456747⟩ := w456747 n q (N * (p₀ * ε)) (N * (b₀ * ε)) c₁
  choose e one using fun i => one i g M₀ N q (a i) (b₀ * ε) ((c + 2) * c₂ + c) w457948 inr w789438 w314287 (Nat.pos_of_mul_pos_left (w986238 i ▸ p1))
    (mul_pos w277002 pp) w841755
  simp only [← w986238] at one
  obtain ⟨u, hu⟩ := w073506 (.X + .X ^ n ^ 2 + (.X + 2) ^ c)
  obtain ⟨v, w573381⟩ := w073506 ((.X + 1) * ((.X + 2) ^ u + .X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i))
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hu w573381
  refine ⟨_, mul_pos w314287 p1, v, fun η D ι X t B α r τ M k T s w807418 w910061 ex M0 w654583 w292208 pl β hβ => ?_⟩
  obtain ⟨Y, x1, w838305, w862646, w023185⟩ : ∃ Y, X + M + B ≤ Y ∧ M ^ D.n ^ 2 ≤ Y ∧ (X + B + 2) ^ c ≤ Y ∧
      ∀ j ≤ k + 1, ∀ f ≤ (c + 2) * c₂ + c + ∑ i, e i, (j : ℝ) * ((Y : ℝ) + T + k + 2) ^ f ≤ β := by
    have := hu (X + M + B)
    refine ⟨(X + M + B + 2) ^ u, by omega, le_trans (by gcongr <;> omega) (show (X + M + B) ^ n ^ 2 ≤ _ by omega),
      le_trans (by gcongr; omega) (show (X + M + B + 2) ^ c ≤ _ by omega), fun j a f b => le_trans ?_ hβ⟩
    have : (X + M + B + 2) ^ u ≤ (X + M + k + B + T + 2) ^ u := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast le_trans (by gcongr ?_ * ?_ ^ ?_ <;> omega) (w573381 (X + M + k + B + T))
  obtain ⟨B₀, fr⟩ := v761929 (D := D)
  have w321856 := fun i l h => w917971 (pl i l h).2.2.1 w862646
  have w756057 := w651009 w910061 (show X ≤ Y by omega)
  have : ∀ i l, w925012 D B (t i) l → ∃ 𝒥, w625294 (b₀ * ε) (p₀ * ε) D l (τ i l) 𝒥 ∧ (∀ y ∈ w409063 D (w093127 l), (𝒥 ^ N) y ≠ 0) ∧
      ∀ T y, w039537 l y = y → w467740 D T y → ∀ T' ≥ (Y + T + 2) ^ c₁,
        w809348 D (τ i l) B₀ (N * (p₀ * ε)) (N * (b₀ * ε)) (𝒥 ^ N) y T' ((T' + 2) ^ c₁) := fun i l h => by
    obtain ⟨𝒥, w630743, w367541⟩ := w110828 D l _ _ _ w807418 s (w321856 i l h)
    obtain ⟨_, _, ld⟩ := w492612 D₀ _ _ _ _ C.w996675.1 (C.inv i).1 (C.inv i).2.1 (W.ok i).1 n
    obtain ⟨H, φ, -, u, -⟩ := ld D ι X _ B _ l s w807418 w910061 (fun _ => ex i) (pl i l h).1 (pl i l h).2.1
    have w962180 : ∀ ζ : ℂ, ζ ≠ 0 → w625294 (b₀ * ε) (p₀ * ε) D l (τ i l) fun x => ζ * 𝒥 x ^ ε := fun ζ z =>
      ⟨w772980 ((w902096 D).algebraMap_mem ζ).1 w630743 ε, ‖ζ‖ ^ 2, by positivity, fun y m => by
        rw [pow_mul, pow_mul, ← w367541 y m, norm_mul, norm_pow]; ring⟩
    obtain ⟨σ, w118748, w320200⟩ := w775860 D l _ _ Y w807418 s w756057.2.2.2.2.1 (w321856 i l h) _ B₀ fr (w789438 D l _ _ _ _ _ _ _ w807418 s (w321856 i l h) ⟨H, φ, _, u⟩
      (w962180 1 one_ne_zero))
    obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq σ w314287
    have z := ne_zero_pow w314287.ne' w118748
    obtain ⟨_, _, -, -, sg⟩ := (w321856 i l h).w481399
    refine ⟨_, w962180 ζ z, fun y m => pow_ne_zero N (mul_ne_zero z (pow_ne_zero _ fun o => (pow_pos (sg y m).1.2.det_pos b₀).ne (by
      rw [← w367541 y m, o]; simp))), ?_⟩
    simpa only [Pi.pow_def, mul_pow, one_mul] using w320200
  choose! 𝒥 w962180 w271445 w320200 using this
  have w562150 : ∀ i i' l l' γ T y φ, w925012 D B (t i) l → w925012 D B (t i') l' → γ ∈ D.w499190 3 → w039537 l y = y → w039537 l' (v089970 γ y) = v089970 γ y → w467740 D T y →
      w367322 ((X + B + T + 2) ^ c) (τ i l y) (τ i' l' (v089970 γ y)) φ → v413262 ((Y + T + 2) ^ ((c + 2) * c₂ + c)) (Sum.elim
        (w514042 D (τ i' l') M₀ (N * (b₀ * ε)) (𝒥 i' l' ^ N) (v089970 γ y)) (D.w825404 (v930430 D γ) y ^ (N * (p₀ * ε)) •
          w514042 D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y)) := fun i i' l l' γ T y φ h h' m f f' sp is => by
    have o : (X + B + T + 2) ^ c ≤ (X + B + T + 2) ^ c + (Y + T) := Nat.le_add_right _ _
    refine w675059 (w456747 D l l' _ _ _ _ ((X + B + T + 2) ^ c + (Y + T)) B₀ _ _ γ φ y w807418 s (w651009 w756057 (by omega)).2.2.2.2.1 fr
      (w917971 (w321856 i l h) (by omega)) (w917971 (w321856 i' l' h') (by omega)) m f f' (w871686 sp (by omega)) ⟨is.1, is.2.1.imp fun _ a =>
        ⟨a.1, a.2.1.trans o, a.2.2⟩, is.2.2.1.trans (Nat.cast_le.2 o), is.2.2.2⟩ (w271445 i l h y ⟨sp.1.1, f⟩)
      (w271445 i' l' h' _ ⟨(w507632 m sp).1.1, f'⟩) fun T' a => ?_) ?_ one_ne_zero one_ne_zero fun _ => rfl
    · replace a := (Nat.pow_le_pow_left (show Y + T + 2 ≤ _ by omega) c₁).trans a
      exact ⟨w320200 i l h T y f sp T' a, w320200 i' l' h' T _ f' (w507632 m sp) T' a⟩
    · exact_mod_cast v115716 (t := Y + T) (Nat.pow_le_pow_left (show X + B + T + 2 ≤ _ by omega) c) (Nat.zero_le _) le_rfl (Nat.le_add_right _ c)
  have w166225 := w912113 (D := D) w654583
  have ok : ∀ i l, w925012 D B (t i) l → v364617 M₀ N (b₀ * ε) ((c + 2) * c₂ + c) (p₀ * ε) q D l (r i l) (τ i l) (𝒥 i l) (D.w499190 M) Y :=
    fun i l h => ⟨w321856 i l h, w962180 i l h, (w441847 M0 w654583).imp_right (.imp_right (le_trans' w838305)), fun γ m a T y f sp => by
      obtain ⟨φ, is⟩ := (pl i l h).2.2.2.1 γ (w166225 m) T y f sp.1
      have := (w003778 (w166225 m) ⟨sp.1.1, f⟩).2
      rw [w343873 a] at is this
      exact w562150 i i l l γ T y φ h h (w166225 m) f this sp is⟩
  choose w794211 w414988 using fun x : w810138.w529675 g M₀ → ℂ => show ∃ a, x ≠ 0 → a ≠ 0 ∧ ∃ j, a = x j from
    (em (x = 0)).elim (fun o => ⟨0, absurd o⟩) fun o => (Function.ne_iff.1 o).elim fun j h => ⟨_, fun _ => ⟨h, j, rfl⟩⟩
  replace w414988 := fun i l h y f (sp : w467740 D T y) => w414988 (w514042 D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) fun o =>
    ((ok i l h).fr 1 (one_mem _) (by simp [w277309]) T y f sp).1 (by
    rw [w964983.P.v834731, o]; simp)
  have w330657 := (mul_le_mul_of_nonneg_left (w176132 (by positivity) (le_add_of_nonneg_right k.cast_nonneg) le_rfl) k.cast_nonneg).trans
    (w023185 k (by omega) _ (Nat.le_add_right _ _))
  refine ⟨fun i l y => w794211 (w514042 D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) ^ k, fun l x h kt => ?_, fun i l h => ?_⟩
  · obtain ⟨φ, is⟩ := w292208 l T x h kt
    have := w562150 0 1 _ _ 1 T x φ (h 0) (h 1) (one_mem _) (kt.2.1 0) (by rw [w964983.P.v834731, kt.2.1]) kt.1 (by rwa [w964983.P.v834731])
    rw [w964983.P.v834731, show v930430 D 1 = 1 from w533388, w827375 cn kt.1.1.1, one_pow, one_smul] at this
    have o := fun i => w414988 i _ (h i) x (kt.2.1 i) kt.1
    exact w237539 this k w330657 (Function.ne_iff.2 ⟨0, pow_ne_zero _ (o 0).1⟩) (Fin.forall_fin_two.2
      ⟨(o 0).2.elim fun j a => ⟨.inr j, congrArg (· ^ k) a⟩, (o 1).2.elim fun j a => ⟨.inl j, congrArg (· ^ k) a⟩⟩)
  obtain ⟨w674330, w399631, -, w514551, w532452⟩ := pl i l h
  obtain ⟨m, o, φ, sp, hφ⟩ := one i D ι Y t _ l _ _ _ M k s w807418 w756057 ex ⟨w674330.1, w674330.2.1, w278755 w674330.2.2 (by omega)⟩ w399631 M0 (by omega) (ok i l h)
    fun H φ ι' s B' j l' a b d e f h => (w532452 H φ ι' s B' j l' a b d e f h).imp fun _ => .imp_left (le_trans' (by gcongr <;> omega))
  have w291764 := w023185 1 (by omega) _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  refine ⟨m, φ, le_trans (by exact_mod_cast o.trans (by rw [one_mul]; gcongr; omega)) w291764, sp, fun y f s' => ?_⟩
  obtain ⟨n1, j, a⟩ := w414988 i l h y f s'
  refine ⟨pow_ne_zero _ n1, w237539 (hφ T y f s') 1 w291764 (Function.ne_iff.2 ⟨none, pow_ne_zero _ n1⟩) ?_, fun γ m => ?_⟩
  · rintro (_ | j')
    exacts [⟨.inl j, (congrArg (· ^ k) a).trans (pow_one _).symm⟩, ⟨.inr j', (pow_one _).symm⟩]
  obtain ⟨ψ, is⟩ := w514551 γ (w166225 m) T y f s'.1
  have h' := w930779 A.v424036 w857745 s (w166225 m) h
  have f' := (w003778 (w166225 m) ⟨s'.1.1, f⟩).2
  obtain ⟨w570428, j', a'⟩ := w414988 i _ h' _ f' (w507632 (w166225 m) s')
  exact w237539 (w562150 i i _ _ γ T y ψ h h' (w166225 m) f f' s' is) k w330657 (Function.ne_iff.2 ⟨0, pow_ne_zero _ w570428⟩) (Fin.forall_fin_two.2
    ⟨⟨.inl j', congrArg (· ^ k) a'⟩, .inr j, (congrArg₂ (· * · ^ k) (pow_mul _ _ _) a).trans (mul_pow _ _ _).symm⟩)

omit C in
theorem w992991 (cn : w731612) (mu : w224452) (w857745 : w260610) (w927490 : w637927) (w110828 : w193751) (w789438 : w775104) (w775860 : w457180) (w456747 : w212028) (w457948 : U.w449764)
    (inr : w600750) : w867876 := fun D₀ y₀ t₀ cr n => by
  obtain ⟨W, w927490⟩ := w927490 D₀ y₀ t₀ cr
  obtain ⟨c, q, η, w512593, w927490⟩ := w927490 n
  obtain ⟨_, _, _, _, _, _, C⟩ := cr
  choose w w579066 e h using fun g => gen W w492612 w377887 w368667 C.cut n cn mu w857745 w110828 w789438 w775860 w456747 w457948 inr c g q
  have p := Finset.prod_pos fun g (_ : g ∈ Finset.range (c + 1)) => w579066 g
  refine ⟨(∏ g ∈ Finset.range (c + 1), w g + 1 + 2) * ∑ g ∈ Finset.range (c + 1), e g, ⟨_, η⟩, ⟨p, w512593⟩,
    fun D ι X t s w807418 w910061 ex M k B T M0 w654583 => ?_⟩
  obtain ⟨g, gc, α, r, τ, w292208, pl⟩ := w927490 D ι X t B s w807418 w910061 ex
  replace gc := Finset.mem_range_succ_iff.2 gc
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem w gc
  have l : u ≤ ∏ g ∈ Finset.range (c + 1), w g := Nat.le_of_dvd p (Dvd.intro_left _ hu.symm)
  have := v115716 (x := u * k) (t := X + M + k + B + T) (by
    rw [pow_succ]; exact Nat.mul_le_mul (l.trans (w962675 _ _)) (by omega)) (Nat.zero_le _) le_rfl (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) gc))
  refine (congrArg (fun a => ∃ F, w889322 D _ t η _ B T a _ F) ((congrArg (· * k) hu).trans (mul_assoc _ _ _))).mpr
    (h g η D ι X t B α r τ M (u * k) T s w807418 w910061 ex M0 w654583 w292208 pl _ (le_trans ?_ (this.trans_eq (by push_cast; rfl))))
  exact_mod_cast Nat.pow_le_pow_left (by omega) _

end w581521.w569026.Ab
