import P.M73177

set_option autoImplicit false
noncomputable section
namespace w581521.w260169
open Matrix Complex Metric Filter Topology
open W (w997872 w225675 w056596 w409063 w625294 w261951 w710748)
open w926680 (w770535 v974390 w917840 w975152 w738794 v508713 w181703 w786125 w394847 w240200 w523590)
open w964983 (w379299 v376252 w731612)
variable {D : w063846}

theorem w229263 {S : Set ℂ} {m w : ℂ} {δ : ℝ} (hn : S.Nonempty) (hm : m ≠ 0) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b * m - w‖ ≤ δ) :
    ‖w996693 S * m - w‖ ≤ 2 * δ := by
  have e : ∀ b, ‖b - w / m‖ * ‖m‖ = ‖b * m - w‖ := fun b => by rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hm]
  have := w093090 (w := w / m) (δ := δ / ‖m‖) hn fun b hb =>
    ⟨(h b hb).1, (le_div_iff₀ (norm_pos_iff.2 hm)).2 (e b ▸ (h b hb).2)⟩
  rwa [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.2 hm), e] at this

section
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : w467740 G X e d}
  {j : G → X → ℂ} {w : X → ℝ} (J : S.v405338 j w)
include J
theorem w467740.v405338.v122109 (x : X) : j 1 x = 1 := mul_left_cancel₀ (J.v164908 1 x) (by simpa using (J.mul 1 1 x).symm)
theorem w467740.v405338.v308409 (g : G) (x : X) : j g⁻¹ (g • x) = (j g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← J.mul, inv_mul_cancel, J.v122109])
theorem w467740.v405338.w225675 (g : G) (v : ℂ) (k : ℕ) : ‖v‖ * √(w (g • S.y) ^ k) = ‖v / j g S.y ^ k‖ := by
  have a : w S.y = 1 := le_antisymm (J.w579066 _).2.1 (by simpa [S.v385319] using (J.w579066 S.y).2.2)
  rw [eq_inv_of_mul_eq_one_left ((J.w962180 g S.y).trans a), inv_pow, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), norm_div, norm_pow, div_eq_mul_inv]
end

theorem v054334 {gp : v508713} {e : ℕ} {d : Fin 2 → ℕ} {S : w467740 (v527414 gp D) D.X e d} (hy : S.y = w253539 D) (hq : ∀ x z, S.q x z = √(v974390 D x z))
    (J : S.v405338 (fun g x => w917840 D g x) fun x => v376252 D x) {ι : Type} (l : ι → w427199 D.n ℝ) (f : ι → w295602 D.n ℝ → ℂ) (k : ℕ) (r : ℝ)
    (B : ℂ) : ∃ Φ : w523590 D.n → ℂ, Measurable Φ ∧ (∀ g, ‖Φ g‖ ≤ 1) ∧ ∀ g : v527414 gp D, Φ g.1 = w996693 {b | ∃ (a : ι) (x : D.X),
      (g • x).1 ∈ w409063 D (l a) ∧ S.q S.y x < r ∧ f a (g • x).1 / w917840 D g x ^ k / B = b} := by
  let w772680 : w523590 D.n → Set ℂ := fun g => {b | ∃ p : {p : ι × D.X // p.2.1 ∈ w409063 D (l p.1)},
    g ∈ {g : w523590 D.n | √(v974390 D D.y₀ (of g *ᵥ p.1.2.1)) < r} ∧ f p.1.1 p.1.2 * w917840 D (of g) p.1.2 ^ k / B = b}
  have co : Continuous (of : w523590 D.n → w427199 D.n ℝ) := continuous_id
  refine ⟨fun g => w996693 (w772680 fun i j => (of g)⁻¹ i j), (w527982 (fun p => by
      have := (co.matrix_mulVec (continuous_const (y := p.1.2.1))).sub (continuous_const (y := D.y₀))
      exact isOpen_lt (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt continuous_const) fun p =>
      (continuous_const.mul (((((continuous_const.matrix_mul (co.matrix_map continuous_ofReal)).matrix_mul
        continuous_const).matrix_mul continuous_const).add continuous_const).matrix_det.pow k)).div_const B).comp w543616,
    fun _ => w766323 _, fun g => ?_⟩
  have w140793 : (fun i j => (of g.1)⁻¹ i j : w523590 D.n) = (g⁻¹).1 := rfl
  refine (congrArg (fun m => w996693 (w772680 m)) w140793).trans (congrArg w996693 (Set.ext fun b => ?_))
  have e1 : ∀ x : D.X, √(v974390 D D.y₀ (of (g⁻¹).1 *ᵥ (g • x).1)) = S.q S.y x := fun x => by
    rw [hq, hy]; exact congrArg (fun z : D.X => √(v974390 D D.y₀ z)) (inv_smul_smul g x)
  have e2 : ∀ a (x : D.X), f a (g • x).1 * w917840 D (of (g⁻¹).1) (g • x).1 ^ k = f a (g • x).1 / w917840 D g x ^ k := fun a x => by
    rw [div_eq_mul_inv, ← inv_pow]; exact congrArg (_ * · ^ k) (J.v308409 g x)
  refine ⟨fun ⟨⟨⟨a, x⟩, hx⟩, p, q⟩ => ?_, fun ⟨a, x, hx, p, q⟩ =>
    ⟨⟨(a, g • x), hx⟩, (e1 x).trans_lt p, (congrArg (· / B) (e2 a x)).trans q⟩⟩
  obtain ⟨x, rfl⟩ : ∃ z, x = g • z := ⟨g⁻¹ • x, by simp⟩
  exact ⟨a, x, hx, (e1 x).symm.trans_lt p, (congrArg (· / B) (e2 a x)).symm.trans q⟩

theorem v791119 (cn : w731612) (tr : w975152) (w292208 : w738794) (gp : v508713) (nu : w181703) (cl : w786125) (ap : w394847) (pr : w240200) : w710748 :=
    fun D t η h1 h2 hη => by
  obtain ⟨e, d, S, μ, hy, hq, hN, hΛ, hA, hl, J, -⟩ :=
    v657442 tr w292208 gp nu cl (t := t) ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, (w253539 D).2⟩, h2⟩
  replace J := J cn
  obtain ⟨C, hC⟩ := pr D
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have w643057 : 2 ≤ ‖B‖ := by linarith [Real.one_le_exp S.v130047.le]
  have w858269 : 0 < ‖B‖ := by linarith
  have w971503 := norm_pos_iff.1 w858269
  obtain ⟨R, c₁, hR⟩ := hC (1 / 8 / ‖B‖) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := J.fin ap hη (R := |R| + 1) (by positivity) (ε := 1 / 12) (by norm_num)
  obtain ⟨c₂, h₂⟩ := w164983 hδ
  refine ⟨max (max c₁ c₂) ⌈C * ‖B‖⌉₊, fun k hk Γ Ω ι _ s l K f W hΓ _ hγ hf hK => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨τ, t0, hτ, w456038, w475049⟩ := h₂ k hk.1.2
  rw [w475049] at W
  have w580876 : ∀ g : v527414 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have H := hτ k w456038 {x | x.1 ∈ Ω} ι s (fun a => {x | x.1 ∈ w409063 D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) (fun a x => f a x)
    ⟨fun a g hg x => (v817048 g hg x).trans (hΛ _ _).symm,
      fun a x hx => let ⟨h, m, e, c⟩ := W.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((w580876 _).trans e), c⟩,
      fun h hh i => by
        obtain ⟨a, rfl, u, m, n, c⟩ := W.den h.1 h.2 (w580876 h ▸ hh) i
        exact ⟨a, rfl, ⟨u, m⟩, (hN _ _).2 n, c⟩,
      fun h hh a b w537118 w582664 u hu v w573381 fa fb x hx q => by
        rw [hq, w580876] at q
        obtain ⟨z, w617143, w020316, w209388⟩ := W.w442782 h.1 h.2 (w580876 h ▸ hh) a b w537118 w582664 ⟨u, u.2, (hN _ _).1 hu, by rw [← w537118]; exact fa⟩
          ⟨v, v.2, (hN _ _).1 w573381, by rw [← w582664]; exact fb⟩ x.1 hx ⟨x.2, (Real.sqrt_le_iff.1 q).2⟩
        exact ⟨⟨z, w020316⟩, W.sub a b w617143, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, w209388⟩, hK a b z w617143⟩,
      fun a => hl _ (hf a).1⟩ fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((hf a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.w579066 x).1.le k)] at this
  obtain ⟨Φ, m1, w066881, w356495⟩ := v054334 hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, w179229⟩, w780697⟩ := hR k hk.1.1 Φ m1 w066881
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (w179229 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m w976298 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    have := mul_le_mul_of_nonneg_right (w780697 g.1 g.2).1 w858269.le
    rw [← w580876, e] at this
    refine le_trans (le_of_eq ?_) (this.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    simp only [w225675, norm_mul]; ring
  · let γ' : v527414 gp D := ⟨γ.1, (hΓ γ n).1⟩
    have key : ∀ a (g : v527414 gp D) (x : D.X), (((γ' * g) • x).1 ∈ w409063 D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ w409063 D (l a)) ∧
        ((g • x).1 ∈ w409063 D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / w917840 D (γ' * g).1 x ^ k =
          f a (g • x).1 / w917840 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := hγ ⟨γ, n⟩ a
      rw [mul_smul, show w917840 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨v817048 γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.v164908 γ' (g • x))))⟩
    have := (w780697 γ.1 γ'.2).2.1 (fun g w894435 => (w356495 (γ' * ⟨g, w894435⟩)).trans ((w356495 ⟨g, w894435⟩).trans (congrArg w996693 ?_)).symm) y m
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    obtain ⟨φ, p1, p2⟩ := H g fun x hx => w976298 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
    have lt : ∀ x : D.X, k * v974390 D D.y₀ x < R → S.q S.y x < (|R| + 1) * τ := fun x h => by
      rw [hq, hy]
      refine (Real.sqrt_lt' (by positivity)).2 (show v974390 D D.y₀ x < _ from ?_)
      have a1 := mul_lt_mul_of_pos_right h (pow_pos t0 2)
      rw [mul_right_comm, w456038, one_mul] at a1
      rw [mul_pow]
      exact a1.trans_le (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self R, abs_nonneg R]) (sq_nonneg τ))
    have w747348 := (w780697 g.1 g.2).2.2 (fun x => φ (μ (D.co D.y₀ x)) / B) (2 * (1 / 12 / ‖B‖)) ⟨fun ξ => φ (μ ξ) * B⁻¹,
      (p1.comp μ.differentiableOn (by
        rintro _ ⟨x, ⟨a1, a2⟩, rfl⟩; exact ⟨⟨x, a1⟩, lt _ a2, hA _⟩)).mul_const _, fun _ _ => div_eq_mul_inv _ _⟩ fun g' m' h' => by
      obtain ⟨⟨a, x, w087246, w105579⟩, w358612⟩ := p2 ⟨g', m'⟩ (lt _ (by rwa [w580876]))
      rw [show Φ (g.1 * g' : w427199 D.n ℝ) = _ from w356495 (g * ⟨g', m'⟩)]
      refine w229263 ⟨_, a, x, w087246, w105579, rfl⟩ (pow_ne_zero k (J.v164908 ⟨g', m'⟩ (w253539 D))) ?_
      rintro _ ⟨a, x, w087246, w105579, rfl⟩
      obtain ⟨w862949, w343697⟩ := w358612 a x w087246 w105579
      rw [hA, w580876, hy] at w343697
      refine ⟨by rw [norm_div, div_le_iff₀ w858269]; linarith, ?_⟩
      rw [div_mul_eq_mul_div, ← sub_div, norm_div]
      exact div_le_div_of_nonneg_right w343697 w858269.le
    have w583709 := ((p2 1 (by rw [one_smul, S.v385319]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.v385319]; positivity)).2
    have w462446 := (J.w225675 g (f a (g • S.y).1) k).symm.trans_le ((hf a).2 _ m)
    refine (J.w225675 g _ k).trans_le ?_
    rw [show w917840 D (1 : v527414 gp D).1 S.y = 1 from J.v122109 _, one_pow, mul_one, mul_one, one_smul, hA] at w583709
    rw [← w580876, show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at w747348
    rw [show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at w583709
    simp only [Pi.sub_apply]
    generalize φ _ = P, w917840 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at *
    have w810668 : ‖P / B‖ ≤ 1 := by
      rw [norm_div, div_le_one w858269]
      linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
    have w623347 : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := w747348.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl w810668) (by positivity))).trans (le_of_eq (by ring)))
    rw [le_div_iff₀ w858269, ← norm_mul, sub_mul, div_mul_cancel₀ _ w971503, div_mul_eq_mul_div] at w623347
    rw [sub_div]
    linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
end w581521.w260169
