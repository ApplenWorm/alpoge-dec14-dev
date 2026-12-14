import P.M33731
import P.M59628
import P.M04030

set_option autoImplicit false
noncomputable section
namespace w175273.J
open w581521 w175273.L w892357 w810138.F Matrix Metric MvPolynomial
open w810138 (w478944 w890648)
open w228282 (v482476 w419489)
open w228282.N (w368519 w418514 w203803)
open w299695 (w042895)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {κ κ' S : Type}
def w661631 (d : ℕ) (p : B.P r) : Prop := w056784.w334230 p.1 ∧ w399838.w583508 B.D d p.2
theorem w661631.v509008 {d} {p : B.P r} (h : w661631 d p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
def w351293 (Θ : B.P r → κ → ℂ) (𝔲 : w228282.Sub r) (Q : S → ℕ → B.P r → Prop) (d C : ℕ) : Prop :=
  ∀ (e : ℕ) (β : Type) (f : β → MvPolynomial κ ℂ), 0 < e → e ≤ d → (∀ i, w042895 Set.univ d (f i)) → ∀ s (k N : ℕ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, w661631 d p ∧ (∀ i, eval (Θ p) (f i) = 0) ∧ w457948 (w240665 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ (1 / (e : ℝ)) < F.card →
    ∃ x : ℂ → B.P r, w676963 x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (Θ (x t)) (f i) = 0) ∧
      ∀ l, w496948 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) → w890648 (1 + w457948 (l ⊓ w240665 𝔲 (x 0)) (x 0)) fun t => v811181 (x t)
theorem w460362 {N c e : ℕ} {Y : ℝ} (e0 : 0 < e) (w590009 : 1 ≤ Y) (w362124 : N ≤ Y) :
    (((N + 2) ^ (c + 1) : ℕ) : ℝ) ^ (1 / (((c + 1) * e : ℕ) : ℝ)) ≤ 3 * Y ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (c + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), one_div]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (show _ ≤ 3 * Y by push_cast; linarith) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 e0))).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
variable (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) {Φ : ℕ → ℕ} {𝒮 : w911996} {𝒟 : w228282.v974137 g r M 𝔲} {d : ℕ}
include a l1
theorem w350398 (h : w837530.w928044 Φ 𝒮) (lv : w056784.v080436 6 g M) (φ : w417289 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (w785716 : w837530.w863139 ⟨r, 𝔲, 𝒟, B⟩ d) : w351293 (w228768 (w228282.co M) ((𝒮.C B.D).θ M)) 𝔲
    (fun (_ : Unit) N p => ∃ l, w668408 l p ∧ w117227 l N ∧ v460018 l p ⊆ v460018 (w240665 𝔲 p) p) d (Φ d) := fun e β f e0 w644468 hf _ k N F n1 hF hc => by
  have w419095 : w228282.w642562.w886607 𝔲 := 𝒟.symm
  choose! l w747348 w583709 w462446 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, u1, rfl, u, w780697, w991243⟩ := h g M lv _ φ d w785716 e β N F l f e0 w644468 n1 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, w747348 p m, w583709 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change x 0 ∈ v460018 (l p') p' at u
  have L := (l1 g r B).2
  obtain ⟨w570428, w074350, -⟩ := ((L _ _).2 ((L _ _).1 (w747348 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, w780697, fun k v w => w599192 (w991243 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, w490815⟩ := And.intro (w718281 a v w570428) (w718281 a v ((L _ _).1 ((l1 g r B).1 𝔲 w419095 _ (hF _ m).1.v509008).1).1)
  refine w505933 l1 v1 v3 ?_
  rw [v2, w490815, w074350, ← w118672 a l1 w419095 (hF _ m').1.v509008 (w462446 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (w462446 p' m')
theorem w620071 (y₀ : w281848) (two : w616915) (h : w837530.w802649 Φ 𝒮) (lv : w056784.v080436 6 g M) (φ : w417289 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (w785716 : w837530.w863139 ⟨r, 𝔲, 𝒟, B⟩ d)
    {B₂ : w892357 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : w234091.w028215 e) (w537118 : w837530.w753068 B₂ d) : w351293 (w228768 (w228282.co M) ((𝒮.C B.D).θ M)) 𝔲
      (fun s : {s : B.P r // w661631 d s} => w096865 e 𝔲 s.1) d (Φ d) := fun n β f e0 w644468 hf ⟨s, hs⟩ _ N F w966260 hF hc => by
  have w419095 : w228282.w642562.w886607 𝔲 := 𝒟.symm
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨w731930, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  choose! l w747348 w583709 w462446 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, x1, rfl, u, w838305, w991243⟩ := h g M lv _ φ d w785716 B₂ e s q w537118 hs.1 hs.2 n β N F l f e0 w644468 w966260 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, w747348 p m, w583709 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change w403562 e s (x 0) ∈ v460018 (l p') (w403562 e s p') at u
  refine ⟨x, x1, m, w838305, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (w747348 p' m')).2 _).1 u
  obtain ⟨w570428, w074350⟩ := (L _ _).1 ad
  obtain ⟨v3, w490815⟩ := w718281 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 w419095 _ (hF _ m).1.v509008).1).1
  obtain ⟨⟨k₂, w456038, w475049, -⟩, k₃, w303567, w824431, w353047⟩ := And.intro (w731930 s hs.v509008 k _ v) (w731930 s hs.v509008 _ _ v3)
  obtain ⟨v1, v2⟩ := w718281 a w456038 w570428
  refine w599192 (w991243 k₂ w456038 fun t o => w475049.ge ⟨_, w t o, rfl⟩) (Nat.add_le_add_left ((w505933 l1 v1 w303567 ?_).trans w353047.le) 1)
  rw [v2, w475049, w824431, w490815, ← w118672 a l1 w419095 (hF _ m').1.v509008 (w462446 p' m' _ (hF _ m).1.v509008 ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, w802905, rfl⟩, w538570⟩
  exact ⟨o, ⟨w802905, w462446 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 w802905) ((w074350 _).1 w538570)⟩, rfl⟩
include x₀ w749342
theorem w110880 (h3 : 3 ∣ M) {c₀ 𝒯} (hg : w228282.w767388 g M c₀ 𝒯) (D : w228282.v974137 g r M 𝔲) (M0 : 0 < M) {η : B.P r → κ → ℂ} {Θ : B.P r → κ' → ℂ}
    (w097175 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, w478944 (Θ x) (Θ z) ↔ z ∈ w059429 M (v460018 (v482476 g 𝔲, ⊥) x))
    (w398810 : ∀ p ∈ B.X r, dim (B.X r) (w357546 Θ) (v657442 M 𝔲 p) + Module.finrank ℚ 𝔲 = w457948 (w240665 𝔲 p) p)
    (co : ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, w003027 (B.X r) (w357546 Θ) fun x z => x ∈ B.X r ∧ z = v481252 γ δ x)
    (ju : ∀ V (Z : w228282.w380327 g r M 𝔲) (x : ℂ → B.P r), v556251 (B.X r) (w357546 Θ) V → w676963 x → (x 0).1 ∈ Z.v129527 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, w496948 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) →
        w890648 (1 + w457948 (l ⊓ w240665 𝔲 (x 0)) (x 0)) fun t => v811181 (x t)) → v383889 (B.X r) Θ (v657442 M 𝔲) V (x 0))
    (red : ∀ z ∈ B.X r, ∃ γ, w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, w661631 d (v481252 γ δ z)) {Γ : Finset (w810138.w467740 (g + r))}
    (hΓ : ∀ γ, w419489 γ → ∃ γ' ∈ Γ, w419489 γ' ∧ γ'⁻¹ * γ ∈ w228282.w457624 g r M) {T : Finset (w473129 B.D.n)}
    (t2 : ∀ δ ∈ B.D.w499190 3, ∃ δ' ∈ T, δ' ∈ B.D.w499190 3 ∧ δ'⁻¹ * δ ∈ B.D.w499190 M) {C ω : ℕ}
    (nu : Γ.card * T.card * Fintype.card (w228282.w570889 r → w810138.w529675 g M) * C * 3 ≤ ω) {V} (hV : v556251 (B.X r) (w357546 Θ) V)
    (w574703 : ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, ∀ Z : w228282.w380327 g r M 𝔲, (∀ i, (Z.β' i).degree = 4 * M) → ∃ (β : Type) (f : β → MvPolynomial κ ℂ),
      (∀ k, w042895 Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (η z) (f k) = 0) ↔ z ∈ v481252 γ δ '' V ∧ z.1 ∈ Z.Z)
    {Q : S → ℕ → B.P r → Prop} (hC : w351293 η 𝔲 Q d C) (e : ℕ) {n : ℕ} (n0 : 0 < n) (nd : (e + 1) * n ≤ d) (s) (k N : ℕ) (Y : ℝ)
    (F : Finset (B.P r)) (w590009 : 1 ≤ Y) (w362124 : N ≤ Y) (h1 : ∀ p ∈ F, p ∈ V ∧ dim (B.X r) (w357546 Θ) (v657442 M 𝔲 p) = k ∧
      ∀ z ∈ v460018 (v482476 g 𝔲, ⊥) p, ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, Q s ((N + 2) ^ (e + 1)) (v481252 γ δ z))
    (h2 : ∀ p ∈ F, ∀ q ∈ F, w478944 (Θ p) (Θ q) → p = q) (h4 : ω * Y ^ (1 / (n : ℝ)) < F.card) : ∃ p ∈ F, v383889 (B.X r) Θ (v657442 M 𝔲) V p := by
  classical
  have w841755 := a.b.w860498 g r M c₀ 𝒯 hg
  have tr : ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, ∀ W, v556251 (B.X r) (w357546 Θ) W → v556251 (B.X r) (w357546 Θ) (v481252 γ δ '' W) ∧
      (w989219 (B.X r) (w357546 Θ) W → w989219 (B.X r) (w357546 Θ) (v481252 γ δ '' W)) ∧
        dim (B.X r) (w357546 Θ) (v481252 γ δ '' W) = dim (B.X r) (w357546 Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.w127998 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show w373349 (fun x z => x ∈ B.X r ∧ z = v481252 γ δ x) W = v481252 γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (w368519 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => w031880 (γ := γ) (δ := δ) (x := x) (B := B) w749342 l1 D.symm i d h
  have s2 := (a.b.w404797 g r M c₀ 𝒯 hg 𝔲 D).2
  choose Z₀ w223984 y2 using w228282.C.w335968 (g := g) (M := M) D.symm
  choose Z w501625 w512847 using fun (γ : Γ.filter w419489) (o : w228282.w570889 r → w810138.w529675 g M) => w228282.w334846.w080628 a.G a.l (w228282.w334846.v627290 a.G a.l a.b) M0
    (dvd_trans ⟨2, rfl⟩ hg.w441847.2.1) w841755 (Z₀ o) (Finset.mem_filter.1 γ.2).2
  obtain ⟨⟨⟨γ₀, δ₀⟩, w737203⟩, F', u1, w780697, w991243⟩ := w228282.N.w546767 (β := (Γ.filter w419489 × T.filter (· ∈ B.D.w499190 3)) × (w228282.w570889 r → w810138.w529675 g M))
    (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (1 / (((e + 1) * n : ℕ) : ℝ))) (fun _ => (C : ℝ)) (fun i p => ∃ q ∈ B.X r,
      w478944 (Θ p) (Θ q) ∧ w457948 (w240665 𝔲 q) q = w457948 (w240665 𝔲 p) p ∧ (v481252 i.1.1.1 i.1.2.1 q).1 ∈ (Z i.1.1 i.2).v129527 ∩ (Z i.1.1 i.2).Z ∧
        w661631 d (v481252 i.1.1.1 i.1.2.1 q) ∧ Q s ((N + 2) ^ (e + 1)) (v481252 i.1.1.1 i.1.2.1 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := w368519 hV a1
    choose o ho using (w841755.off _ m.1).2
    obtain ⟨w462446, -, -, _, -, w810668⟩ := s2 _ _ (y2 o _ m.1 ho)
    obtain ⟨z, w617143, w020316⟩ : ∃ z ∈ v460018 (v482476 g 𝔲, ⊥) p, z.1 ∈ (Z₀ o).Z := ⟨(_, p.2), ⟨(((a.l.w556812 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (w810668.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => w234091.v780494 B.e (B.π τ) p.2)
        (by ext i j; simp [w228282.v918804, w228282.v394629])) (v286093.w529582 (w105584 m))⟩, (w810668.self_of_nhdsWithin m.1).2⟩
    obtain ⟨w209388, -, w574720⟩ := w396265 a l1 D.symm m w617143
    obtain ⟨γ, g1, δ, g2, w731638⟩ := red z w209388
    obtain ⟨⟨γ', w969539, w120277, w393090⟩, δ', w002667, w817409, w029795⟩ := And.intro (hΓ γ g1) (t2 δ g2)
    obtain ⟨w087246, -, w105579⟩ := mm _ (w228282.w822929 a.l w393090) _ (w912113 x₀.lv _ h3 w029795) z w209388
    have w358612 := w512847 ⟨γ', Finset.mem_filter.2 ⟨w969539, w120277⟩⟩ o _ w393090 _ ⟨w462446 w617143.1, w020316⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨w969539, w120277⟩⟩, ⟨δ', Finset.mem_filter.2 ⟨w002667, w817409⟩⟩), o), _, w087246, (w097175 p m _ w087246).2 ⟨_, w393090, _, w029795, z, w617143, rfl⟩, w105579.trans w574720, ?_⟩
    rw [← w873907 a (w228282.w822929 a.l w393090) w120277 _ _ w209388]
    refine ⟨w358612, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨w731638, a3 z w617143 γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left (w460362 n0 w590009 w362124) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Nat.cast_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))))).trans nu)) (Real.rpow_nonneg (by linarith) _)) h4)
  choose! q w087246 w105579 w358612 w862949 w343697 w330112 using w780697
  obtain ⟨w674330, w399631⟩ := And.intro (Finset.mem_filter.1 γ₀.2).2 (Finset.mem_filter.1 δ₀.2).2
  have w165243 := fun p m => h1 p (u1 m)
  obtain ⟨β, f, f1, f2⟩ := w574703 _ w674330 _ w399631 (Z γ₀ w737203) fun i => (w501625 _ _ i).trans (by rw [w223984, mul_one])
  obtain ⟨x, v1, v2, v3, w490815⟩ := hC _ β f (Nat.mul_pos e.succ_pos n0) nd f1 s (k + Module.finrank ℚ 𝔲) _
    (F'.image fun p => v481252 γ₀.1 δ₀.1 (q p)) (Nat.one_le_pow _ _ (by omega)) (Finset.forall_mem_image.2 fun p m => ⟨w343697 p m,
      (f2 _ (w343697 p m).v509008).2 ⟨⟨_, w418514 hV (w165243 p m).1 (w087246 p m) (w105579 p m), rfl⟩, (w862949 p m).2⟩,
      by rw [(mm _ w674330 _ w399631 _ (w087246 p m)).2.2, w358612 p m, ← w398810 p (w368519 hV (w165243 p m).1), (w165243 p m).2.1], w330112 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, w277002, w747348⟩ := w105579 p hp
        obtain ⟨b', w583709, w462446⟩ := w203803 (w105579 p' hp')
        rw [← w764554 a w674330 δ₀.1 (w087246 p' hp'), ← show _ = v481252 _ _ (q p') from e, w764554 a w674330 _ (w087246 p hp), w747348, smul_smul] at w462446
        exact ⟨_, mul_ne_zero w583709 w277002, w462446⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ w674330 _ w399631 V hV).1
  obtain ⟨W, w247127, w187560, w850106, w392929, w705478⟩ := ju _ (Z γ₀ w737203) x c1 v1 (e0 ▸ (w862949 p m).1) (fun t o => (f2 _ (w231901 v1 t o)).1 (v3 t o)) w490815
  obtain ⟨-, w747348, w583709⟩ := tr _ (w228282.w208700 a.l w674330) _ (inv_mem w399631) W w247127.1
  have pm := w368519 hV (w165243 p m).1
  refine ⟨p, u1 m, _, w747348 w247127, w418514 (w747348 w247127).1 ⟨_, w187560, e0 ▸ w764554 a w674330 _ (w087246 p m)⟩ pm (w203803 (w105579 p m)),
    Set.image_subset_iff.2 fun z o => (w850106 o).elim fun z' h => ?_, w392929.trans w583709.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, w764554 a w674330 _ (w368519 hV h.1)]
    exact h.1
  · obtain ⟨w462446, -, w810668⟩ := mm _ (w228282.w208700 a.l w674330) _ (inv_mem w399631) z (w368519 w247127.1 o)
    have w623347 := (mm _ w674330 _ w399631 _ (w087246 p m)).2.2
    rw [e0] at w623347
    have := And.intro (And.intro (w398810 _ w462446) (w398810 z (w368519 w247127.1 o))) (And.intro (And.intro (w398810 p pm) (w398810 _ (w368519 w247127.1 w187560)))
      (And.intro (w705478 z o) (w358612 p m)))
    omega
end w175273.J
