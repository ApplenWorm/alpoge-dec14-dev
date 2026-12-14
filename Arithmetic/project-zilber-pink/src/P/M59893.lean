import P.M10720
import P.M53171

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w896752
open Matrix Finset w314652 w765703 w820644 w581521.L NumberField
open E (w870640)
open w926680 (w871141)
open W (w039537)
section
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q) {A : w476069 D₁.n}
theorem w584151 {A₀ : w427199 D.n ℂ} (h : b.J' * w871141 A.1 = A₀ * b.J') {l : w682678} (v : v921748 l) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (w733344 l A).1.map v.κ = A₀.map σ * b.J'.map σ := by
  rw [← Matrix.map_mul, ← h, Matrix.map_mul, w085679]
  exact congrArg _ (ext fun _ _ => map_ratCast v.κ _)
theorem w800970 {k : GL (Fin D.n) ℂ} (h : b.w938593 A k.1) : b.J' * w871141 A⁻¹.1 = k⁻¹.1 * b.J' :=
  w169351 (X := GeneralLinearGroup.map (Rat.castHom ℂ) A) h.2
theorem w823280 {n : ℕ} (A : w427199 n ℂ) (σ : ℂ ≃+* ℂ) : (A - 1).map σ = A.map σ - 1 := by
  rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
theorem w579304 (pl : w210422) {k : GL (Fin D.n) ℂ} (h : b.w938593 A k.1) {l : w682678} (v : v921748 l) {r R : ℝ} (w575353 : 0 ≤ r)
    (a : ∀ σ : ℂ ≃+* ℂ, w779333 v.toVal r ((k.1 - 1).map σ) ∧ w779333 v.toVal r ((k⁻¹.1 - 1).map σ))
    (e : (v.ν q)⁻¹ * (r * (v.ν q)⁻¹) ≤ R) (w588463 : 1 ≤ R) : w488775 (w972854 l) R (w733344 l A) :=
  w006661 ⟨v387518 b pl v w575353 fun σ => ⟨_, w584151 b h.2 v σ, w823280 _ σ ▸ (a σ).1⟩,
    v387518 b pl v w575353 fun σ => ⟨_, w584151 b (w800970 b h) v σ, w823280 _ σ ▸ (a σ).2⟩⟩ (max_le e w588463)
theorem w554895 (w159169 : w078328) (e : ε ∈ w481399 D.L ℂ) {k : GL (Fin D.n) ℂ} (g : k ∈ G D.L ℂ) (h : b.w938593 A k.1) {𝔱 : w508236 D.n} {x : w295602 D.n ℝ}
    (a : D.w668408 𝔱 x) (f : ∀ s ∈ v015092 𝔱, k.1 *ᵥ s = s) : A ∈ Q D₁ ∧ w039537 A.1 (w039537 (w622489 ℚ b.ι) x) = w039537 (w622489 ℚ b.ι) x := by
  have : w039537 A.1 (w039537 (w622489 ℚ b.ι) x) = w039537 (w622489 ℚ b.ι) x := by
    change w343542 _ *ᵥ w343542 _ *ᵥ _ = w343542 _ *ᵥ _
    rw [mulVec_mulVec, ← w932100]
    refine w234091.w763171.w904596 (fun s m => ?_) x a.2.2
    have := w652169 b (A := A.1 * w622489 ℚ b.ι * replicateCol Unit s) (B := w622489 ℚ b.ι * replicateCol Unit s) (by
      rw [w709852, w709852, w709852, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc k.1, w480633,
        ← w183834.1 g.2 ε e, Matrix.mul_assoc]
      exact congrArg _ (ext fun i _ => congrFun (f (fun i => (s i : ℂ)) (Submodule.subset_span ⟨s, m, funext fun _ =>
        Complex.ofReal_ratCast _⟩)) i))
    rw [w506176, w506176]
    exact congrArg w729349 (funext fun i => congrFun₂ this i ())
  exact ⟨((w159169 D₁).1 A h.1).2.2 ⟨_, b.w910061.2.2.1.2.2.2.1 x a.1, this.symm ▸ b.w910061.2.2.1.2.2.2.1 x a.1⟩, this⟩
end
theorem w132691 {n : ℕ} {L : w148367 n} {K : Type} [Field K] {k : GL (Fin n) K} (g : k ∈ G L K) {a : w295602 n K} (h : k.1 *ᵥ a = a) :
    k.1 * ad L K a = ad L K a * k.1 := by
  have : w954675 L k.1 := g.1.1
  rw [this a, h]
theorem w600122 {n : ℕ} {L : w148367 n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : w295602 n R) :
    ad L S (f ∘ x) = (ad L R x).map f := ext fun i j => by simp [ad, Matrix.sum_apply]
theorem w101144 {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : w427199 n R) (x : w295602 n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem w266718 {l : w682678} (v : v921748 l) (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem w355150 {x y m a : ℝ} (m0 : 0 < m) (a0 : 0 < a) (h : x ≤ 1) (k : m ≤ y * a) : x / y ≤ m⁻¹ * a := by
  have w253539 : 0 < y := (mul_pos_iff_of_pos_right a0).1 (m0.trans_le k)
  rw [div_le_iff₀ w253539, mul_assoc, le_inv_mul_iff₀ m0, mul_comm a]
  exact (mul_le_of_le_one_right m0.le h).trans k

set_option maxHeartbeats 800000 in
theorem w150603 (cls : w447711) (ex : w745613) (w159169 : w078328) (pl : w210422) : w794137 := by
  intro c₁
  obtain ⟨cc, cls⟩ := cls (c₁ * c₁)
  refine ⟨(6 + 1 + 1) * cc + c₁ + 5, fun D D' D₁ i c q q₁ s τ b qq hn hF sp => ?_⟩
  have q0 := b.w910061.2.1
  have w936624 := s.w451517.1.fa.2.2.1
  have ex := (ex _ _ _ _ _ b w936624).2.1
  have cm := w777801.w579732 s.w022064.1.pt.2.2 s.fl.1
  obtain ⟨_, w663594, w444354⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨w552813, hh⟩ := tor pl s.w022064.1 qq q0 τ.w504903.mem.1 τ.w504903.ty.w084346.1
  obtain ⟨w507285, hx⟩ := tor pl s.w022064.1 qq q0 τ.w504903.mem.2.1 τ.w504903.ty.w084346.2.1
  obtain ⟨u1, w780697, w991243, u4⟩ := s.un
  obtain ⟨w247127, -, w187560, -, w850106, w392929, w705478, -⟩ := s.w451517.1.ww
  have u0 := left_ne_zero_of_mul_eq_one w780697
  obtain ⟨co, f1, ⟨k₁, g1, e1, w791086⟩, w674330, n1⟩ := hh _ u0
  obtain ⟨δ, w816496⟩ := ex k₁ g1 (e1 ▸ w674330.2 _ s.fl.1 s.fl.2.1 ((le_sup_left : s.L ≤ _) u1) w780697)
  obtain ⟨w, w585824⟩ := ex _ w247127 fun x y => have := s.fl.1.1; w777801.w130735 fun σ a =>
    congrFun₂ (w705478 σ (ext fun x y => a _ (s.fl.2.2.1 x y).2)) x y
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i.p ^ q₁.factorization i.p * i.p' ^ q₁.factorization i.p') ^ 3 := ⟨_, rfl⟩
  obtain ⟨-, -, -, pp, w296076, -, w837989, -⟩ := s.hy
  have w828684 : 0 < Q := hQ ▸ pow_pos (mul_pos (pow_pos pp.pos _) (pow_pos w296076.pos _)) 3
  obtain ⟨π, m, w455392, m0, hm, -, w553975, w407744⟩ := cls (s.L ⊔ i.F) Q τ.𝓛 τ.a τ.v ((IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul (by
      have := s.w022064.1.pt.2.2.1
      have := s.w022064.2.1.pt.2.2.1
      exact (IntermediateField.finrank_le_of_le_right le_sup_left).trans (s.w022064.2.2.trans (by omega))) hF)) w828684 fun l w222759 h =>
    (τ.pl l w222759).1 (((Nat.Prime.dvd_mul l.2).1 (l.2.dvd_of_dvd_pow (hQ ▸ h))).elim
      (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _)
  have mp : ∀ l : w682678, 0 < (τ.v l).ν m := fun l => (τ.v l).ν.pos (Nat.cast_ne_zero.2 m0.ne')
  have lp : ∀ (l : w682678) k, (1 : ℝ) ≤ l.1 ^ k := fun l k => one_le_pow₀ (v596482 l).le
  have w771126 : ∀ l σ, ¬ (l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).v821721 ρ ∧ w822690 (s.L ⊔ i.F) σ ρ) → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * 1 := fun l σ h =>
    pow_zero (l.1 : ℝ) ▸ (w407744 l σ 0 (Or.inr ⟨rfl, h⟩)).1
  have w068440 : ∀ l (σ : ℂ ≃+* ℂ), (τ.v l).ν (σ π) ≤ 1 ∧ (τ.v l).ν m ≤ (τ.v l).ν (σ π) * l.1 ^ τ.a l := fun l σ => by
    by_cases h : l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).v821721 ρ ∧ w822690 (s.L ⊔ i.F) σ ρ
    · have := w407744 l σ _ (Or.inl ⟨rfl, h⟩)
      exact ⟨(le_mul_of_one_le_right ((τ.v l).ν.nonneg _) (lp l _)).trans this.2, this.1⟩
    · exact ⟨by simpa using (w407744 l σ 0 (Or.inr ⟨rfl, h⟩)).2, (w771126 l σ h).trans
        (mul_le_mul_of_nonneg_left (lp l _) ((τ.v l).ν.nonneg _))⟩
  have w837908 : π ≠ 0 := fun h => (mp ⟨2, Nat.prime_two⟩).not_ge (by simpa [h] using (w068440 ⟨2, Nat.prime_two⟩ (.refl ℂ)).2)
  have w065344 : π / star π ≠ 0 := div_ne_zero w837908 (star_ne_zero.2 w837908)
  obtain ⟨w040329, f2, ⟨k₂, g2, e2, w376330⟩, w399631, -⟩ := hx _ w065344
  obtain ⟨t, w951289⟩ := ex k₂ g2 (e2 ▸ w399631.2 _ s.fl.1 s.fl.2.1 (div_mem w455392 (cm.2.2 starRingAut π w455392).1) (by
    rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.2 w837908), div_self w837908]))
  have w733626 : ∀ (l : w682678) (σ : ℂ ≃+* ℂ) ζ r, ζ ≠ 0 → 0 ≤ r → (∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ ζ ^ k - 1) ≤ r) →
      w779333 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((w507285 ζ - 1).map σ) ∧ w779333 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((w507285 ζ⁻¹ - 1).map σ) :=
    fun l σ ζ r z w575353 h => ⟨(hx ζ z).2.2.2.2 _ σ r w575353 h, (hx _ (inv_ne_zero z)).2.2.2.2 _ σ r w575353 fun k a => by
      rw [map_inv₀, _root_.inv_zpow']; exact h _ (by rwa [abs_neg])⟩
  have w154145 : ∀ (l : w682678) (σ : ℂ ≃+* ℂ) a, 1 ≤ a → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * a → (τ.v l).ν m ≤ (τ.v l).ν (σ (star π)) * a →
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * a) ^ 2 := fun l σ a a1 h h' k =>
    w978020 _ (one_le_mul_of_one_le_of_one_le (v207317 _ pl m0) a1) (by
      rw [map_div₀, map_div₀]; exact w355150 (mp l) (one_pos.trans_le a1) (w068440 l σ).1 h') (by
      rw [map_div₀, inv_div, map_div₀]; exact w355150 (mp l) (one_pos.trans_le a1) (w068440 l (starRingAut.trans σ)).1 h)
  have fin : ∀ (l : w682678) (a : ℝ), 1 ≤ a → let R := ‖((q₁ * m : ℕ) : ℚ_[l]) ^ ((6 + 1 + 1) * cc + c₁ + 5)‖⁻¹ * a ^ 2
      ((τ.v l).ν q₁)⁻¹ * ((((τ.v l).ν m)⁻¹ * a) ^ 2 * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R := fun l a a1 => by
    have w747348 := v207317 (τ.v l).toVal pl q0
    have w583709 := v207317 (τ.v l).toVal pl m0
    have w462446 := one_le_mul_of_one_le_of_one_le w747348 w583709
    rw [norm_pow, ← inv_pow, ← w266718 (τ.v l), Nat.cast_mul, map_mul, mul_inv]
    generalize ((τ.v l).ν q₁)⁻¹ = x at *
    generalize ((τ.v l).ν m)⁻¹ = y at *
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w462446 (by omega : 3 ≤ _)) (sq_nonneg a)),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ w462446) (one_le_pow₀ a1)⟩
    exact (le_mul_of_one_le_right (by positivity) w583709).trans_eq (by ring)
  have w807418 : ∀ (A : w476069 D₁.n) (k : GL (Fin D.n) ℂ), b.w938593 A k.1 → (∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), w779333 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k.1 - 1).map σ) ∧
      w779333 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k⁻¹.1 - 1).map σ)) → w692049.w962158 (q₁ ^ ((6 + 1 + 1) * cc + c₁ + 5)) A.1 := fun A k h a =>
    ((w159169 D₁).2.1 _ A (pow_pos q0 _)).1.1 fun l => by
      have w747348 := v207317 (τ.v l).toVal pl q0
      rw [Nat.cast_pow, norm_pow, ← inv_pow, ← w266718 (τ.v l)]
      exact w579304 b pl h (τ.v l) (by positivity) (a _) (by
        rw [← pow_succ, ← pow_succ']; exact pow_le_pow_right₀ w747348 (by omega)) (one_le_pow₀ w747348)
  have w863670 : ∀ (A : w476069 D₁.n) (k : GL (Fin D.n) ℂ), k ∈ G D.L ℂ → b.w938593 A k.1 → k.1 *ᵥ τ.x = τ.x → A.1 * t.1 = t.1 * A.1 :=
    fun A k g h f => w652169 b (by
      rw [w709852, w709852, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, w951289.2, Matrix.mul_assoc, Matrix.mul_assoc, h.2, w951289.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, w737641 τ.w504903.ty.w084346.2.1 w040329 (w132691 g f)])
  have w569702 := w554895 b w159169 w936624 g1 w816496 s.w022064.1.pt.1 (e1 ▸ f1)
  have w558785 := w554895 b w159169 w936624 w247127 w585824 s.w022064.1.pt.1 fun a m => (w187560 a m).1
  refine ⟨δ, w, t, _, m, ?_, w585824, w816496, e1 ▸ co, m0, hm.trans ((v049081 (a := 6 + 1 + 1) ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))), ?_, ⟨(w554895 b w159169 w936624 g2 w951289 s.w022064.1.pt.1 (e2 ▸ f2)).1, w183834.2 ?_⟩, fun l => ?_⟩
  · rintro rfl
    have k := congrArg (· * b.J) w816496.2
    simp only [Units.val_one, w395442, Matrix.mul_one, Matrix.mul_assoc, b.w403562.1, ← w183834.1 g1.2 _ w936624] at k
    refine τ.w504903.ty.mem.2.2.2.2.1 (w128633 D.mem ?_)
    rw [← τ.w504903.ty.mem.1, ← s.w451517.1.fa.2.1, ← mulVec_mulVec, τ.w504903.ty.mem.1, w329292 w936624]
    refine w306400 τ.w504903.ty.w084346.1 fun j a y m => ?_
    have := congrArg (· *ᵥ y) k
    simp only [← mulVec_mulVec, e1, co j y m, mulVec_smul] at this
    rw [← mulVec_mulVec, w719129.1 m, mulVec_smul, zero_mulVec, smul_eq_zero, Int.cast_eq_zero, or_iff_not_imp_left]
    refine fun w271445 => (smul_eq_zero.1 (show (s.u ^ j - 1) • s.ε *ᵥ y = 0 by rw [sub_smul, one_smul, ← this, sub_self])).resolve_left
      (sub_ne_zero.2 fun e => u4 j.natAbs (Int.natAbs_pos.2 w271445) (by have := abs_le.1 a; omega) ?_)
    rcases j.natAbs_eq with h | h <;> rw [h] at e
    · rwa [zpow_natCast] at e
    · rwa [_root_.zpow_neg, inv_eq_one, zpow_natCast] at e
  · rw [add_assoc]
    refine w379915 (by omega) ?_ (by have := Nat.le_of_dvd q0 qq; rw [pow_one]; omega)
    rw [hQ]
    exact v049081 (a := 2) (sq (q₁ + 2) ▸ Nat.mul_le_mul ((Nat.ordProj_le _ q0.ne').trans (by omega))
      ((Nat.ordProj_le _ q0.ne').trans (by omega))) 3
  · have ub : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), v.ν (σ s.u) ≤ (v.ν q₁)⁻¹ := fun v σ => w564647 v pl q0 σ (by
      obtain ⟨k, rfl⟩ := qq
      rw [Nat.cast_mul, mul_right_comm]; exact w991243.mul (isIntegral_natCast k))
    have w821038 : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) (A : w427199 D.n ℂ), w789840 q A → w779333 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((A - 1).map σ) := fun v σ A h => by
      rw [w823280, sub_eq_add_neg]
      exact w867180 ((w614080 v pl q0 σ (w489444 h qq)).add (w612345 (w867180 w770000 (v207317 v pl q0))))
        (le_self_pow₀ (v207317 v pl q0) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨w569702.1, w807418 _ _ w816496 fun v σ => ?_, w569702.2⟩
      have p := pow_nonneg (inv_nonneg.2 (v.ν.nonneg q₁)) c
      have w615437 : v.ν (σ s.u)⁻¹ ≤ (v.ν q₁)⁻¹ := by rw [← map_inv₀ σ, ← eq_inv_of_mul_eq_one_right w780697]; exact ub v (starRingAut.trans σ)
      rw [e1, w791086, pow_succ]
      exact ⟨n1 v σ _ p fun k => w978020 v (v207317 v pl q0) (ub v σ) w615437, (hh _ (inv_ne_zero u0)).2.2.2.2 v σ _ p fun k =>
        w978020 v (v207317 v pl q0) (map_inv₀ σ s.u ▸ w615437) (by rw [map_inv₀ σ, inv_inv]; exact ub v σ)⟩
    · exact ⟨w558785.1, w807418 _ _ w585824 fun v σ => ⟨w821038 v σ _ w850106, w821038 v σ _ w392929⟩, w558785.2⟩
  · rintro _ (rfl | rfl)
    exacts [w863670 _ _ g1 w816496 (e1 ▸ f1 _ τ.w504903.mem.2.1), w863670 _ _ w247127 w585824 (w187560 _ τ.w504903.mem.2.1).1]
  have tb : ∀ r R, 0 ≤ r → (∀ (σ : ℂ ≃+* ℂ) (k : ℤ), |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ r) →
      ((τ.v l).ν q₁)⁻¹ * (r * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R → w488775 (w972854 l) R (w733344 l t) := fun r R w575353 h k =>
    w579304 b pl w951289 (τ.v l) (mul_nonneg w575353 (inv_nonneg.2 ((τ.v l).ν.nonneg _))) (fun σ => e2 ▸ w376330 ▸ w733626 l σ _ r w065344 w575353 (h σ)) k.1 k.2
  refine ⟨fun h => ?_, fun h => by
    simpa only [one_pow, mul_one] using tb _ _ (sq_nonneg _) (fun σ => w154145 l σ 1 le_rfl (w771126 l σ fun k => h k.1)
      (w771126 l (starRingAut.trans σ) fun k => h k.1)) (fin l 1 le_rfl), fun w222759 => ⟨pow_mul' (l.1 : ℝ) 2 _ ▸ tb _ _ (sq_nonneg _)
        (fun σ => w154145 l σ _ (lp l _) (w068440 l σ).2 (w068440 l (starRingAut.trans σ)).2) (fin l _ (lp l _)), fun β t₀ d w265582 => ?_⟩⟩
  · have w277002 := (τ.v l).ν.pos (Nat.cast_ne_zero.2 q0.ne')
    have w747348 : (τ.v l).ν q₁ ^ 3 < 1 := pow_lt_one₀ w277002.le (by
      rw [w266718, w225675 l q0]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (v596482 l) (l.2.factorization_pos_of_dvd q0.ne' (h.trans (w837989.trans qq))).ne')) three_ne_zero
    have w583709 : ∀ σ : ℂ ≃+* ℂ, (τ.v l).ν (σ π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ => by
      have := (pl 2).2.1 (τ.v l).toVal _ (map_isIntegral_int σ w553975)
      rw [map_div₀, map_div₀, map_natCast, map_sub, map_one, div_le_one ((τ.v l).ν.pos (Nat.cast_ne_zero.2 w828684.ne'))] at this
      refine this.trans ?_
      rw [w266718, w266718, w225675 l q0, w225675 l w828684, inv_pow, ← pow_mul]
      refine inv_anti₀ (one_pos.trans_le (lp l _)) (pow_le_pow_right₀ (v596482 l).le ((l.2.pow_dvd_iff_le_factorization w828684.ne').1 ?_))
      rw [hQ, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ 3
      rcases (Nat.Prime.dvd_mul l.2).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 pp).1 h]; exact dvd_mul_right _ _
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 w296076).1 h]; exact dvd_mul_left _ _
    have w462446 : ∀ σ σ' : ℂ ≃+* ℂ, (τ.v l).ν (σ π / σ' π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ σ' => by
      have k := (τ.v l).w173738 (σ' π) (-(σ' π - 1))
      rw [(τ.v l).ν.map_neg, neg_sub, add_sub_cancel, map_one] at k
      replace k := (le_max_iff.1 k).resolve_right ((w583709 σ').trans_lt w747348).not_ge
      rw [div_sub_one ((map_ne_zero σ').2 w837908), map_div₀, show σ π - σ' π = σ π - 1 + -(σ' π - 1) by ring]
      exact (div_le_self ((τ.v l).ν.nonneg _) k).trans (((τ.v l).w173738 _ _).trans
        (max_le (w583709 σ) (((τ.v l).ν.map_neg _).trans_le (w583709 σ'))))
    exact tb _ _ (by positivity) (fun σ k _ => w999156 _ w747348.le (by rw [map_div₀]; exact w462446 σ (starRingAut.trans σ)) (by
      rw [map_div₀, inv_div]; exact w462446 (starRingAut.trans σ) σ) k) ⟨by field_simp; rfl, le_rfl⟩
  have key : ∀ σ : ℂ ≃+* ℂ, ∃ (ρ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ≠ 0 ∧ b.J'.map σ * (w320304 (τ.v l) (d.t₀⁻¹ * w733344 l t)).1 = (w507285 ζ).map ρ * b.J'.map σ ∧
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (ρ ζ ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * 1) ^ 2 := fun σ => by
    have w960401 : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (w320304 (τ.v l) (w733344 l t)).1 = k₂.1.map σ * b.J'.map σ := w584151 b w951289.2 (τ.v l)
    rw [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
    by_cases h : ∃ ρ, (τ.v l).v821721 ρ ∧ w822690 i.F σ ρ
    · obtain ⟨ρ, w685942, w412269⟩ := h
      have w702372 : (l.1 : ℂ) ^ τ.a l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
      obtain ⟨cl, -, ⟨k₃, -, w694113, w447797⟩, -⟩ := hx _ w702372
      have w744651 : b.J' * (w320304 (τ.v l) d.t₀).1 = k₃.1 * b.J' := w382937 fun j => by
        have := w800385 d.ty.1.w084346.2.1
          (f := (b.J' * d.t₀.1.map (τ.v l).κ).mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _))
          (g := (k₃.1 * b.J').mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _)) (fun i _ y m => by
            change _ *ᵥ ((τ.v l).κ ∘ y) = _ *ᵥ ((τ.v l).κ ∘ y)
            rw [← mulVec_mulVec, ← mulVec_mulVec, w694113, cl i _ (w719129.2 (by
              rw [← w265582.on.2.2.2, mulVec_mulVec, ← w380714 b w936624, ← mulVec_mulVec, w600122, w101144, w719129.1 m, ← mulVec_smul]
              exact congrArg _ (funext fun _ => by simp))), w101144, d.tt.2.2 i y m, ← mulVec_smul]
            exact congrArg _ (funext fun _ => by simp [_root_.zpow_mul])) (Pi.single j 1)
        rwa [show (Pi.single j 1 : _ → ℂ) = (τ.v l).κ ∘ Pi.single j 1 from funext fun k => by
          simp [Pi.single_apply, apply_ite (τ.v l).κ]]
      have z0 := mul_ne_zero (inv_ne_zero w702372) w065344
      have o := w771126 l starRingAut fun ⟨_, ρ, w685942, w412269⟩ => by
        obtain ⟨a, ha, a0⟩ := s.w022064.1.pt.2.2.2.1
        exact a0 (Complex.conj_eq_iff_im.1 ((w412269 a ((le_sup_left : s.L ≤ _) ha)).trans (sp l w222759 ρ w685942 (fun z hz =>
          (w412269 z ((le_sup_right : i.F ≤ _) hz)).symm.trans (s.fl.1.2 z hz ρ).2) a ha)))
      have o' := w407744 l (.refl ℂ) _ (Or.inl ⟨rfl, w222759, .refl ℂ, fun _ => rfl, fun _ _ => rfl⟩)
      have e : (τ.v l).ν (((l.1 : ℂ) ^ τ.a l)⁻¹ * (π / star π)) = (τ.v l).ν π * l.1 ^ τ.a l / (τ.v l).ν (star π) := by
        rw [map_mul, map_inv₀, map_pow, map_div₀, w266718, Padic.norm_p, inv_pow, inv_inv]; ring
      refine ⟨ρ, _, z0, ?_, fun k => w978020 _ (by simpa using v207317 _ pl m0) (by
        rw [(τ.v l).iso ρ w685942, e]; exact w355150 (mp l) one_pos o'.2 o) (by
        rw [map_inv₀, (τ.v l).iso ρ w685942, e, inv_div]; exact w355150 (mp l) one_pos (w068440 l starRingAut).1 (o'.1.trans_eq (mul_one _).symm))⟩
      rw [show b.J'.map σ = b.J'.map ρ from ext fun x y => w412269 _ (b.rat.2.1 x y), show (w320304 (τ.v l) d.t₀)⁻¹.1 =
        (w320304 (τ.v l) d.t₀)⁻¹.1.map ρ from ext fun _ _ => (w685942 _).symm, ← Matrix.map_mul, w169351 w744651, Matrix.map_mul, Matrix.mul_assoc, w960401,
        ← Matrix.mul_assoc, ← Matrix.map_mul, e2, w447797, w210605 τ.w504903.ty.w084346.2.1 (w450368 (hx _ (inv_ne_zero w702372)).1 w040329) (hx _ z0).1]
    · have k : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := by
        rw [w737641 d.ty.1.w084346.2.1 d.tt.2.2 (by rw [sub_mul, mul_sub, d.cut.1, one_mul, mul_one])]
        refine w382937 fun j => ?_
        rw [← mulVec_mulVec, d.tt.2.2 0 _ (w719129.2 (by
          rw [mulVec_mulVec, mul_sub, ← d.cut.1, ← w329292 d.cut.1, d.cut.2.2.2.1, mul_one, sub_self, zero_mulVec, Int.cast_zero,
            zero_smul])), mul_zero, zpow_zero, one_smul]
      have w744651 : b.J'.map σ * (w320304 (τ.v l) d.t₀).1 = (1 : GL _ ℂ).1 * b.J'.map σ := by
        have := congrArg (b.J'.map σ * (τ.v l).κ.mapMatrix ·) k
        simp only [map_mul, map_sub, map_one, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, RingHom.mapMatrix_apply,
          (w265582.off σ h).1, sub_zero] at this
        exact this.trans (Matrix.one_mul _).symm
      exact ⟨σ, _, w065344, by rw [w169351 w744651, inv_one, Units.val_one, Matrix.one_mul, w960401, e2], w154145 l σ 1 le_rfl
        (w771126 l σ fun ⟨_, ρ, w685942, w412269⟩ => h ⟨ρ, w685942, fun z hz => w412269 z ((le_sup_right : i.F ≤ _) hz)⟩)
        (w771126 l (starRingAut.trans σ) fun ⟨_, ρ, w685942, w412269⟩ => h ⟨ρ, w685942, fun z hz =>
          (congrArg σ (s.fl.1.2 z hz ρ).2).symm.trans (w412269 z ((le_sup_right : i.F ≤ _) hz))⟩)⟩
  have w575353 := mul_nonneg (sq_nonneg (((τ.v l).ν m)⁻¹ * 1)) (inv_nonneg.2 ((τ.v l).ν.nonneg q₁))
  refine w006661 ⟨v387518 b pl (τ.v l) w575353 fun σ => ?_, v387518 b pl (τ.v l) w575353 fun σ => ?_⟩
    ((max_le (fin l 1 le_rfl).1 (fin l 1 le_rfl).2).trans_eq (by rw [one_pow, mul_one])) <;> obtain ⟨ρ, ζ, z0, e, h⟩ := key σ
  · exact ⟨_, e, w823280 _ ρ ▸ (w733626 l ρ ζ _ z0 (sq_nonneg _) h).1⟩
  · obtain ⟨-, -, ⟨k₄, -, w033666, w479424⟩, -⟩ := hx _ z0
    exact ⟨k₄⁻¹.1.map ρ, w169351 (Y := GeneralLinearGroup.map ρ.toRingHom k₄) (e.trans (by rw [← w033666]; rfl)),
      w823280 _ ρ ▸ w479424 ▸ (w733626 l ρ ζ _ z0 (sq_nonneg _) h).2⟩

end w581521.w608183.w896752
