import P.M73849

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w441269.S
open Matrix Complex w581521.L w581521.LT.M
open W (w039537 w093127 w137743 w997872)
open w926680 (w871141 w373212 w697109)
open LT.A (w509195 v921748)
open Top.U (w972854 w246276)
variable {D : w063846} {J : w295602 D.n ℝ} {E : w559729} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ}
  {z : w427199 m ℝ} {n : w509195 → ℤ} {K : w032377 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : w509195 → w892880 ι} {c : w427199 m ℂ}

theorem v569708 (R : w254209 D J E h ν 𝔪 ρ) {Y : w509195 → w892880 ι} (d : δ ≠ 0) (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → Y σ = Y τ)
    (b : ∀ σ, v388347 σ.symm (Y σ) ∈ 𝔪) (s : ∀ σ, (Y (w199037 σ))ᵀ * (diagonal fun p => σ (δ * h p)) +
      (diagonal fun p => σ (δ * h p)) * Y σ = 0) : ∃ x, ∀ σ, v132842 ρ σ x = Y σ := by
  have cm := R.mem.2.1
  have := cm.1
  obtain ⟨F, _, hF⟩ := w330254 E
  obtain ⟨K⟩ := w596096 F
  choose x u v using fun σ => R.lift _ (b σ)
  refine ⟨∑ t, K.s t ∘ x (K.s t), fun σ => ?_⟩
  obtain ⟨t, a⟩ := K.w511153 σ
  have c : ∀ σ τ x, (∀ x ∈ E, σ x = τ x) → v132842 ρ σ x = v132842 ρ τ x := fun σ τ x k => by simp only [w863037, w802607 (R.w536605 _) k]
  have y : v132842 ρ (K.s t) (K.s t ∘ x (K.s t)) = Y (K.s t) := by rw [v132842, w229302, u, w704289]
  rw [show v132842 ρ σ _ = ∑ t, v132842 ρ σ (K.s t ∘ x (K.s t)) by
    simp only [w863037, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm, Finset.sum_eq_single
    (f := fun t => v132842 ρ σ (K.s t ∘ x (K.s t))) t (fun t' _ n =>
      (congrArg (v388347 σ) ((v _ ((K.s t').trans σ.symm)).resolve_left fun k => n (w032377.w145165 fun w m =>
        (σ.symm_apply_eq.1 (k w ((hF w).1 m).1 ((hF w).1 m).2)).trans (a w m)))).trans (map_zero _)) (by simp)]
  rcases v921748.v224196 (σ := K.s t) (ρ := σ) cm fun b u v => (a b ((hF b).2 ⟨u, v⟩)).symm with k | k
  · rw [c _ _ _ k, e _ _ k, y]
  · rw [c σ (w199037 (K.s t)) _ k, e σ (w199037 (K.s t)) k]
    have := add_right_cancel ((y ▸ w449782 R δ (K.s t) (K.s t ∘ x (K.s t))).trans (s (K.s t)).symm)
    refine Matrix.ext fun p q => mul_right_cancel₀ ((K.s t).map_ne_zero_iff.2 (mul_ne_zero d (R.mem.2.2.2 p).2.2)) ?_
    simpa only [mul_diagonal, transpose_apply] using congrFun₂ this q p
section
variable (k : w613442 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {H : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {J' : w295602 H.n ℝ} {w123794 : Submodule ℂ (w892880 ι)}
  (R : w254209 H J' E h ν w123794 (ρ ∘ₗ (w871141 φ).mulVecLin))
include k
theorem w011492 (x) : Q β (fun σ => v132842 (ρ ∘ₗ (w871141 φ).mulVecLin) σ x) (w373212 ϱ (w871141 φ *ᵥ x)) := (k.w343542 _).congr fun σ => by
  rw [v132842, v132842, w374940]; rfl
theorem w433559 (u : Q β X c) {P : w509195 → w892880 ι → Prop} (e : ∀ σ τ Y, (∀ x ∈ E, σ x = τ x) → P τ Y → P σ Y)
    (b : ∀ t, P (K.s t) (X (K.s t))) (σ) : P σ (X σ) := by
  obtain ⟨t, d⟩ := K.w511153 σ
  rw [k.f.w683382 u, w802607 k.f.w841755 d, w802607 k.f.w894435 d, ← k.f.w683382 u]
  exact e _ _ _ d (b t)
include R
theorem w273470 (b : c ∈ w697109 ϱ a φ) : ∃ X, Q β X c ∧ ∀ σ, w145145 w123794 (v388347 σ.symm (X σ)) :=
  (k.w729349 b.1).imp fun _ q => ⟨q, fun σ => (w183834 R).2 fun x => k.f.inj (q.mul (w011492 k x)) ((w011492 k x).mul q) (b.2 x) σ⟩
theorem w675924 (q : Q β X c) (b : ∀ t, w145145 w123794 (v388347 (K.s t).symm (X (K.s t)))) : c ∈ w697109 ϱ a φ :=
  ⟨(k.v081207 k.w342685 q).symm, fun x => k.f.ext' (q.mul (w011492 k x)) ((w011492 k x).mul q) fun t => (w183834 R).1 (b t) x⟩
theorem w831843 {G : w427199 m ℂ} (q : Q β X G) (s : Gᵀ * w871141 ψ * G = w871141 ψ)
    (b : ∀ t, ∃ G', G' * v388347 (K.s t).symm (X (K.s t)) = 1 ∧ ∀ Y ∈ w123794, v388347 (K.s t).symm (X (K.s t)) * Y * G' ∈ w123794) (x) :
    ∃ x', G * w373212 ϱ (w871141 φ *ᵥ x) = w373212 ϱ (w871141 φ *ᵥ x') * G := by
  choose W w747348 w583709 using b
  obtain ⟨G', X', q', e⟩ := k.f.w965849 fun t => v388347 (K.s t) (W t)
  have i := k.f.ext' (q'.mul q) .v122109 fun t => by simpa only [map_mul, w704289, map_one, e] using congrArg (v388347 (K.s t)) (w747348 t)
  have i' := mul_eq_one_comm.1 i
  have it := congrArg transpose i'
  have u := (q.mul (w011492 k (φ := φ) x)).mul q'
  have w := k.w313531 (w871141 φ *ᵥ x)
  rw [transpose_mul, transpose_one] at it
  have y : (G * w373212 ϱ (w871141 φ *ᵥ x) * G')ᵀ * w871141 ψ * 1 + 1ᵀ * w871141 ψ * (G * w373212 ϱ (w871141 φ *ᵥ x) * G') = w599178 β (fun _ => 0) K := by
    rw [transpose_mul, transpose_mul, transpose_one, show w599178 β (fun _ => 0) K = 0 by simp [w599178]]
    generalize w373212 ϱ (w871141 φ *ᵥ x) = r at w
    linear_combination (norm := noncomm_ring) G'ᵀ * w * G' + G'ᵀ * rᵀ * s * G' - G'ᵀ * rᵀ * Gᵀ * w871141 ψ * i' + G'ᵀ * s * r * G' -
      it * w871141 ψ * G * r * G'
  rw [k.w603763, w405450 .v122109 u, w405450 u .v122109, w134968] at y
  have cg : ∀ σ τ : w509195, (∀ x ∈ E, σ x = τ x) → _ = _ := fun σ τ d => (k.f.w683382 u σ).trans ((by
    rw [w802607 k.f.w841755 d, w802607 k.f.w894435 d] : _ = _).trans (k.f.w683382 u τ).symm)
  have := w934953 R
  refine (v569708 R (δ := δ) (left_ne_zero_of_mul (k.v597811 (.refl ℂ) (Classical.arbitrary ι))) cg (w433559 k u
    (P := fun σ Y => v388347 σ.symm Y ∈ w123794) (fun σ τ Y d y => ?_) fun t => by
      simpa only [map_mul, e, v132842, w820839] using w583709 t _ (R.ran _)) fun σ => ?_).imp fun x' v => by
    rw [k.f.ext (w011492 k x') u v, mul_assoc _ G', i, mul_one]
  · obtain ⟨w, y, -⟩ := R.lift _ y
    rw [← w704289 τ Y, ← y, ← w229302 τ w, ← v132842, w863037]
    simp only [← w802607 (R.w536605 _) d, ← w863037]
    rw [v132842, w820839]; exact R.ran _
  · obtain ⟨t, d⟩ := K.w511153 σ
    have := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) y
    rw [cg _ _ d, cg (w199037 σ) (w199037 (K.s t)) fun x m => congrArg star (d x m), funext fun p => d _ (k.w544493 p)]
    simpa only [k.f.w166942, mul_one, transpose_one, one_mul] using this
variable {U : Finset ι} {e g : w427199 m ℂ} (q : Q β (fun _ => v424999 U) e)
include q
theorem w796453 (u : ∀ σ C, w145145 w123794 C → v424999 U * C * v424999 U * v201174 (ν σ) = v201174 (ν σ) * (v424999 U * C * v424999 U)) (y : c ∈ w697109 ϱ a φ) :
    e * c * e * w373212 ϱ (v337716 J) = w373212 ϱ (v337716 J) * (e * c * e) := by
  obtain ⟨w, w555943⟩ := k.w555943
  obtain ⟨X, v, y⟩ := w273470 k R y
  replace v := (q.mul v).mul q
  have b := k.f.ext (v.mul k.w868977) (k.w868977.mul v) fun σ => by
    have := congrArg (v388347 σ) (u σ _ (y σ))
    simp only [map_mul, w704289, w831643, w810995] at this
    generalize v424999 U * X σ * v424999 U = Y at this
    ext p p'
    replace this := congrFun₂ this p p'
    simp only [v201174, ← diagonal_smul, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast; linear_combination -2 * I * this
  rw [w399938, two_smul, map_add, map_add, w256543, mul_add, add_mul, k.v081207 w555943 v, add_left_inj, mul_add, add_mul, ← two_smul ℂ,
    ← two_smul ℂ] at b
  exact smul_right_injective _ two_ne_zero b
theorem w695781 (v : Q β X g) (s : ∀ c ∈ w697109 ϱ a φ, e * c * e * g = g * (e * c * e)) (t C) (y : w145145 w123794 C) :
    v424999 U * C * v424999 U * v388347 (K.s t).symm (X (K.s t)) = v388347 (K.s t).symm (X (K.s t)) * (v424999 U * C * v424999 U) := by
  obtain ⟨c, X', v', b⟩ := k.f.w965849 (Pi.single t (v388347 (K.s t) C))
  have := s c (w675924 k R v' fun t' => by
    rw [b]
    obtain rfl | d := eq_or_ne t' t
    · rwa [Pi.single_eq_same, w820839]
    · rw [Pi.single_eq_of_ne d, map_zero]; exact fun _ _ => by rw [zero_mul, mul_zero])
  replace v' := (q.mul v').mul q
  simpa only [map_mul, b, Pi.single_eq_same, w820839, w831643] using congrArg (v388347 (K.s t).symm)
    (k.f.inj (v'.mul v) (v.mul v') this (K.s t))
omit R in
theorem w903396 (s2 : g * (1 - e) = 1 - e) (s : ∀ c ∈ w697109 ϱ a φ, e * c * e * g = g * (e * c * e)) : ∃ X, Q β X g := by
  have e1 := k.f.ext (q.mul q) q fun _ => w769761 U
  have w694113 := k.v081207 k.w342685 q
  have c1 := s 1 ⟨by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
  have c2 := s _ ⟨rfl, fun x => k.v081207 k.w342685 (k.w343542 _)⟩
  rw [mul_one, e1] at c1
  rw [mul_assoc e, w694113, ← mul_assoc e, e1] at c2
  exact k.w729349 (by linear_combination (norm := noncomm_ring) s2 * w871141 a - w871141 a * s2 - c2 + w871141 a * c1 - w694113 * g + w694113)
omit R q in
theorem w893716 (v : Q β X g) (s : ∀ p ∈ Algebra.adjoin ℂ {w871141 a}, p * p = p → (1 - p + p * g).det = 1) (t) :
    (v388347 (K.s t).symm (X (K.s t))).det = 1 := by
  obtain ⟨p, b⟩ := k.f.v185148 k.pr k.w342685 (k.f.mk' (c := γ.map (K.s t) * β.map (K.s t)) fun t' => ⟨if t' = t then 1 else 0, by
    rw [← Matrix.mul_assoc, k.f.w774495]; split_ifs with d <;> simp [d]⟩) fun t' => ⟨if t' = t then 1 else 0, by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (β.map _), k.f.w774495, k.f.w774495]; split_ifs <;> simp_all⟩
  have := s _ (by rw [b]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _) (show γ.map (K.s t) * β.map (K.s t) * _ = _ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), k.f.v122109, Matrix.one_mul])
  rw [k.f.det v] at this
  exact ((K.s t).symm.toRingHom.map_det (X (K.s t))).symm.trans (by rw [this, map_one])
omit q in
theorem w759872 {G : w427199 m ℂ} {Γ : w892880 ι → w892880 ι} (v : Q β X g) (w522673 : Q β (fun σ => Γ (X σ)) G) (s : gᵀ * w871141 ψ * g = w871141 ψ)
    (o : ∀ (σ : w509195) Y, Γ (v388347 σ Y) = v388347 σ (Γ Y)) (y : ∀ t g', g'ᵀ * diagonal h * v388347 (K.s t).symm (X (K.s t)) = diagonal h →
      (Γ g')ᵀ * diagonal h * v388347 (K.s t).symm (Γ (X (K.s t))) = diagonal h) : Gᵀ * w871141 ψ * G = w871141 ψ := by
  rw [k.w603763, w405450 v v] at s
  rw [k.w603763, w405450 w522673 w522673]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun Y : w892880 ι => (β.map (K.s t))ᴴ * Y * β.map (K.s t)) ?_
  have b := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) s
  have d : (diagonal fun p => K.s t (δ * h p)) = K.s t δ • v388347 (K.s t) (diagonal h) := by
    rw [w721151, ← diagonal_smul]; exact congrArg _ (funext fun p => map_mul _ _ _)
  have := w934953 R
  have tr : ∀ (σ : w509195) (Y : w892880 ι), v388347 σ Yᵀ = (v388347 σ Y)ᵀ := fun _ _ => rfl
  simp only [k.f.w166942, d, mul_smul_comm, smul_mul_assoc] at b ⊢
  have := congrArg (v388347 (K.s t)) (y t (v388347 (K.s t).symm (X (w199037 (K.s t)))) (by
    simpa only [map_mul, w820839, tr] using congrArg (v388347 (K.s t).symm) (smul_right_injective _ (left_ne_zero_of_mul
      ((map_mul _ _ _).symm.trans_ne (k.v597811 (K.s t) (Classical.arbitrary ι)))) b)))
  simp only [o, map_mul, tr, w704289] at this
  rw [this]
end
theorem w562229 (σ : w509195) (Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) (Y : w892880 ι) :
    Ψ.map (MvPolynomial.aeval fun i => Y.map σ i.1 i.2) = (Ψ.map (MvPolynomial.aeval fun i => Y i.1 i.2)).map σ := by
  ext p q
  simpa only [Matrix.map_apply, RingHom.coe_coe] using (w468006 (σ : ℂ →+* ℂ) (fun i => Y i.1 i.2) (Ψ p q)).symm
theorem w317477 : w460411 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M H H' φ φ' J' w196975 w123794 w389179 U U' e R' R u r => by
  obtain ⟨K, γ, α, δ, k⟩ := v457408 M
  obtain ⟨e', (r' : w987681 β _ e')⟩ := k.f.w200996 (w026421 U')
  have q := w461786 r'
  obtain ⟨e1, e2, -⟩ := k.w865818 r'
  obtain ⟨u1, w780697, w991243, u4⟩ := u.sub
  obtain ⟨w280407, w586492⟩ := u.ext
  obtain ⟨Ψ, hΨ⟩ := k.f.w960026 w280407
  extract_lets Γ at w586492
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : w509195) Y, Γ (v388347 σ Y) = v388347 σ (Γ Y) := fun σ Y => by simp only [Γ, ← w123134, w562229]
  clear_value Γ
  refine ⟨e', w484738 ((w709852 _ _).trans (k.f.ext (q.mul (w461786 r)) q fun _ => ?_)), fun b y => ?_, ⟨e1, e2, w675924 k R q fun t => by
    rwa [w831643], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => w796453 k R q u.iso, Ψ, fun g G hG s1 s2 w624511 w886459 w407511 => ?_⟩
  · rw [v424999, v424999, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := w273470 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, w704289, w831643] using congrArg (v388347 σ) (w991243 _ (y σ))
  · simpa only [map_mul, v132842, w704289, w831643, map_zero, RingEquiv.symm_symm] using congrArg (v388347 σ)
      (k.f.inj ((w011492 k x).mul q) .v665726 y σ.symm)
  obtain ⟨X, v⟩ := w903396 k q s2 w624511
  have w522673 := hΨ g X v
  rw [← hG] at w522673
  have y := fun t => w586492.2 (v388347 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, w831643] using congrArg (v388347 (K.s t).symm)
      (k.f.inj (v.mul (Q.v122109.v121055 q)) (Q.v122109.v121055 q) s2 (K.s t))) (w695781 k R q v w624511 t) (w893716 k v w886459 t) (k.f.spec v w407511 _)
  simp only [o] at y
  have s := w759872 k R v w522673 s1 o fun t => (y t).2.2.2
  have R₁ : w254209 D J E h ν 𝔪 (ρ ∘ₗ (w871141 (1 : w427199 D.n ℚ)).mulVecLin) := by
    rw [show w871141 (1 : w427199 D.n ℚ) = 1 from Top.U.w568596, mulVecLin_one, LinearMap.comp_id]; exact M.w744206.1
  refine ⟨fun d => k.f.ext w522673 .v122109 fun σ => by rw [k.f.inj v .v122109 d σ, w586492.1], k.f.ext' (w522673.mul q) (v.mul q) fun t => by
    simpa only [map_mul, w704289, w831643] using congrArg (v388347 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    w831843 k R w522673 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := w273470 k R b
    exact k.f.ext' (v'.mul w522673) (w522673.mul v') fun t => by
      simpa only [map_mul, w704289] using congrArg (v388347 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show w871141 (1 : w427199 D.n ℚ) = 1 from Top.U.w568596, one_mulVec] using w831843 k R₁ w522673 s (fun t => (y t).2.2.1 _
      fun Y b => M.w744206.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.w744206.1.ran _))) x
end w581521.w441269.S
