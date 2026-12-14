import P.M74888
import P.M90512

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace w399838.w561525.w523430
open w581521 w399838.K Matrix MvPolynomial Filter Topology w632733.K
open W (v426578 w039537)
open w337339 (hom)
variable {D : w063846} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {y₀ : w295602 D.n ℝ}
  {η : w295602 D.n ℝ → Fin r → ℂ} {𝒞 : w295602 D.n ℝ → Prop}
theorem v537254 (c : w688233 D β cd) (it : w240050.w291498) (pr : w926680.w487890) (z : w524132 Z) (M0 : 0 < M) (w654583 : 3 ∣ M) (w654877 : v568754.w654877 D M η w) {α q δ} {k : ℂ} {j : ℕ}
    (h : w940399 β α q δ) (q0 : 0 < q) (w450000 : k ≠ 0) (c₀ : 𝒞 y₀) (fx : w039537 α y₀ = y₀) (li : ∀ u a, w240050.w608761 D u y₀ → u y₀ ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y₀, u (w039537 α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y₀, u x = u y₀) (I₀ : Fin (v426578 D + 1) → Fin r)
    (n₀ : W.v778588 D β (fun x => η x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (v426578 D + 1) * (Δ * (w * (v426578 D + 1) + 1) ^ v426578 D + 1)) (hj : j = w * (v426578 D + 1) + 1)
    (l : v426578 D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z) (l' : r ≤ Z ∧ j ≤ Z ∧ r ^ (v426578 D + 1) ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.w387038 (M * q) k (f · i)) → w670450 D f → n ≤ Δ * (k + 1) ^ v426578 D)
    (s : ∀ k ≤ (r + r) * (w * d₀) + (w * j + w * j), ∀ u, D.w387038 (M * q) k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ (∀ i, w123946 Z (t * η y i)) ∧ ∀ i, w123946 Z (t * (k * (δ y ^ w * η (w039537 α y) i)))) :
    w309431 D (w123946 (A 11 Z)) j η fun y I => W.v778588 D β (fun x => η x ∘ I) y ^ w := by
  obtain ⟨η', e'⟩ : ∃ η' : w295602 D.n ℝ → Fin r → ℂ, ∀ y, η' y = fun i => k * δ y ^ w * η (w039537 α y) i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin (v426578 D + 1) → Fin r) → w295602 D.n ℝ → ℂ, ∀ I y, N I y = W.v778588 D β (fun x => η x ∘ I) y ^ w := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : w295602 D.n ℝ → ℂ, ∀ y, N' y = W.v778588 D β (fun x => η' x ∘ I₀) y ^ w := ⟨_, fun _ => rfl⟩
  have w085608 := w162713 w654877
  have f1 : ∀ i, D.w387038 (M * q) w (η · i) := fun i => w414554 (w085608 i) (dvd_mul_right M q)
  have f2 : ∀ i, D.w387038 (M * q) w (η' · i) := fun i => w212795 (w793679 k (h.w357546 M w _ (w085608 i))) fun y _ => (congrFun (e' y) i).trans (mul_assoc _ _ _)
  have w207706 : ∀ I, D.w387038 M (w * j) (N I) := fun I => w212795 (hj ▸ w638585 (pr D M w r η β I M0 w654583 w085608 c.bs).1 w) fun y _ => hN I y
  have w816711 : D.w387038 (M * q) (w * j) N' :=
    w212795 (hj ▸ w638585 (pr D _ w r η' β I₀ (mul_pos M0 q0) (w654583.mul_right q) f2 c.bs).1 w) fun y _ => hN' y
  have w337210 := fun I => w414554 (w207706 I) (dvd_mul_right M q)
  have n1 : N I₀ y₀ ≠ 0 := (hN _ _).trans_ne (pow_ne_zero w n₀)
  have m₀ := (v _ c₀).1
  have law : ∀ y ∈ D.X, k * N' y = (k * δ y ^ w) ^ j * N I₀ (w039537 α y) := fun y m => by
    have := c.w367182 (g := fun x => k * δ x ^ w) (s := fun x => η (w039537 α x) ∘ I₀) (fun i => h.ne.2.2 _ (w085608 _).1.1)
      ((v549765 D).smul_mem (pow_mem h.ne.2.1 w) k) m
    rw [h.wr (fun x => η x ∘ I₀) (fun i => (w085608 _).1.1) y m] at this
    rw [hN, hN', show (fun x => η' x ∘ I₀) = fun x i => k * δ x ^ w * (η (w039537 α x) ∘ I₀) i from funext fun x => by rw [e']; rfl, this, hj]
    ring
  have e1 : ∀ {P : MvPolynomial (Fin r) ℂ}, P.IsHomogeneous j → ∀ y, eval (η' y) P = (k * δ y ^ w) ^ j * eval (η (w039537 α y)) P :=
    fun p y => by rw [e', hom p]
  choose! t t0 t1 t2 using fun y h => (v y h).2
  replace t2 : ∀ y, 𝒞 y → ∀ i, w123946 Z (t y * η' y i) := fun y h i => by
    rw [show η' y i = _ from (congrFun (e' y) i).trans (mul_assoc _ _ _)]; exact t2 y h i
  obtain ⟨g, w586492, G, g1, ⟨x₁, x1, w838305⟩, g2⟩ := v343061 c z (V := fun x => Sum.elim (η x) (η' x)) (Sum.rec f1 f2) (.inl ∘ I₀) m₀ n₀ hd l dim
    (fun k a => s k ((a.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (I₀ 0).pos r))).trans (Nat.le_add_right _ _)))
    fun y h => ⟨(v y h).1, t y, t0 y h, Sum.rec (t1 y h) (t2 y h)⟩
  rw [Fintype.card_sum, Fintype.card_fin] at w586492
  have kl : ∀ H, D.w387038 (M * q) (w * j + w * j) H → (∀ y, 𝒞 y → G y ≠ 0 → H y = 0) → ∀ y ∈ D.X, H y = 0 := fun H a b =>
    (c.w979629 g1.1.1 a.1.1 (s _ (Nat.add_le_add_right w586492 _) _ (w186267 g1 a) fun y m =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 (b y m)))).resolve_left fun u => w838305 (u x₁ x1)
  obtain ⟨a, b, a1, a2, a3, w560602⟩ : ∃ a b : {y // 𝒞 y} → Option (Fin (v426578 D + 1) → Fin r) → ℂ, (∀ y o, w123946 (A 7 Z) (a y o) ∧ w123946 (A 7 Z) (b y o)) ∧
      (∀ y I, b y (some I) * N I y = a y (some I) * N I₀ y) ∧ (∀ y, b y none * N' y = a y none * N I₀ y) ∧ ∀ y o, G y.1 ≠ 0 → b y o ≠ 0 := by
    choose a b a1 a2 a3 using fun (y : {y // 𝒞 y}) (o : Option (Fin (v426578 D + 1) → Fin r)) => g2 y y.2 (o.elim (.inr ∘ I₀) (.inl ∘ ·))
    exact ⟨a, b, a1, fun y I => by rw [hN, hN]; exact a2 y (some I), fun y => by rw [hN, hN']; exact a2 y none, a3⟩
  choose P p1 p2 using fun I => (w654877.2 j _).1 (w207706 I)
  have w180261 := w561525.w214441 7 Z
  obtain ⟨Q, ρ, w087246, w105579, w358612, w862949⟩ := w402094 (Z := A 7 Z) ((w975141 z).w774495 7) ⟨(Fintype.card_fin r).trans_le (l'.1.trans w180261), l'.2.1.trans w180261,
    by simpa using l'.2.2.trans w180261⟩ (x := fun (y : {y // 𝒞 y}) i => t y * η y i) (x' := fun y i => t y * η' y i) (a := a) (b := b)
    (fun y => ⟨fun i => ⟨w203318 (t1 y y.2 i) w180261, w203318 (t2 y y.2 i) w180261⟩, a1 y⟩) ⟨y₀, c₀⟩ I₀ (fun _ _ => Iff.rfl) p1 (ρ := k) ⟨fun y I => by
      rw [hom (p1 _), hom (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ y (v y y.2).1]
      linear_combination t y ^ j * a2 y I, fun y => by
      rw [hom (p1 _), hom (p1 _), e1 (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ _ (h.ne.1 y (v y y.2).1).2, ← law y (v y y.2).1]
      linear_combination t y ^ j * k * a3 y, by
      rw [hom (p1 _), ← p2 _ y₀ m₀]
      exact mul_ne_zero (pow_ne_zero _ (t0 _ c₀)) n1⟩
  simp only [hom (w087246 _).1] at w105579 w358612 w862949
  have w182488 := fun I => w029398 f1 (w087246 I).1
  have w674330 := fun I => kl _ (w673240 (w186267 (w182488 I) (w337210 I₀)) (w186267 (w337210 I) (w182488 I₀))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (w560602 ⟨y, m⟩ (some I) u)) (by
      linear_combination N I₀ y * w105579 ⟨y, m⟩ I - t y ^ j * eval (η y) (Q I₀) * a2 ⟨y, m⟩ I)
  have w399631 := kl _ (w673240 (w186267 (w029398 f2 (w087246 I₀).1) (w337210 I₀)) (w793679 ρ (w186267 w816711 (w182488 I₀)))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (w560602 ⟨y, m⟩ none u)) (by
      linear_combination N I₀ y * w358612 ⟨y, m⟩ - ρ * t y ^ j * eval (η y) (Q I₀) * a3 ⟨y, m⟩)
  have w570428 := right_ne_zero_of_mul w862949
  have w514551 := w609940 c it h m₀ fx li (w182488 I₀).1.1 (w207706 I₀).1.1 w570428 n1 (ρ := ρ * k⁻¹) fun y m =>
    mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero w450000 (pow_ne_zero w (h.ne.1 y m).1))) (by
      have := w399631 y m
      simp only [e1 (w087246 _).1] at this
      linear_combination this + ρ * k⁻¹ * eval (η y) (Q I₀) * law y m - ρ * N' y * eval (η y) (Q I₀) * inv_mul_cancel₀ w450000)
  have w074350 := div_ne_zero w570428 n1
  refine ⟨_, Q, inv_ne_zero w074350, fun I => ⟨(w087246 I).1, w541192 4 7 Z ▸ (w087246 I).2.2, fun y m => (hN I y).symm.trans ((eq_inv_mul_iff_mul_eq₀ w074350).2
    (sub_eq_zero.1 ((c.w979629 (w207706 I₀).1.1 (w673240 (w793679 _ (w337210 I)) (w182488 I)).1.1 fun x m => ?_).resolve_left (fun u => n1 (u _ m₀)) y m)))⟩⟩
  linear_combination -w674330 I x m - N I x * w514551 x m
end w399838.w561525.w523430
