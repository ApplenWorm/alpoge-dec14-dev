import P.M42829
import P.M20756
import P.M71212

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w738394 w892357
open w810138 (v460876 w300491 w805591)
open w228282 (w601501 v708981 v602622 w819929)
section
variable {n g r : ℕ} {D : w194980 n} {μ₀ x : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
theorem w988505 (a : w481439) (o : v132881 D ℂ *ᵥ x = 0) : ∃ S, w373212 e x = v602622 0 0 (w427383 e x) S := by
  obtain ⟨v, S, h⟩ := v321794 e a.l.w057649 (v881710 x)
  obtain ⟨S', h'⟩ := v113116 e a.l.w057649 (w066881 x)
  have : w373212 e x = v602622 0 0 v (S + S') := by
    conv_lhs => rw [← v989340 (D := D) x, o, zero_add, map_add, h, h', w947368 _ _ _ _ a.l.w057649]
    simp
  exact ⟨_, w279770 e this ▸ this⟩
theorem w959873 {q d : ℕ} (ε : Fin r → Fin q) (M : w819929) {lam : w300491 (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
    {w145145 : w295602 g ℂ →ₗ[ℂ] Fin q → w295602 n ℂ} (hm : ∀ b, (∀ t, w145145 b t ∈ G D ℂ 1) ∧
      v345744 e ε (w145145 b) = fromRows (1 : w300491 g) (0 : w300491 g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : w300491 (g + r)) {Γ : w427199 n ℂ} {δ : w427199 B.D.n ℂ} {γ : v460876 g ℂ} (ha : w246276 ℂ e.α * Γ = δ * w246276 ℂ e.α)
    (hr : ∀ x ∈ G D ℂ 1, ∃ S, w373212 e (Γ *ᵥ x) = v602622 0 0 (γ * w427383 e x) S) (h2 : ∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) :
    LinearMap.det (w768082 e ε lam (K * w246276 ℂ e.α) T ∘ₗ v879687 q Γ ∘ₗ v000035 C₁ w145145) =
      (K * δ * (w246276 ℂ e.α * C₁)).det ^ q * (w805591 (w228282.v918804 T) * γ * fromRows (1 : w300491 g) (0 : w300491 g)).det := by
  rw [w246133 _ (v879687 q (K * δ * (w246276 ℂ e.α * C₁))), w472009, w246133 _ (toLin' (w805591 (w228282.v918804 T) * γ * fromRows (1 : w300491 g) (0 : w300491 g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (w295602 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (w145145 0 t + c t)))) = c t
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, h2 _ (c t).2, hl]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (w145145 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S w573381 using fun t => v321794 e M ((hm b).1 t)
    choose S' hS using fun t => v113116 e M (c t).2
    choose S'' hT using fun t => hr _ ((hm b).1 t)
    rw [← mulVec_mulVec, ← (hm b).2, w516381 e ε w573381]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, w800080, mulVec_add, h2 _ (c _).2, map_add, hT, hS, w947368 _ _ _ _ M, add_zero, add_zero, add_zero, w354410,
      Matrix.mul_assoc, w279770 e (w573381 _)]
  · refine fun x y => funext fun t => ?_
    change (K * w246276 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (w145145 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, w509841 e ((hm _).1 _), w509841 e (y.2 t).2, mulVec_zero, add_zero]
end

theorem w225675 (a : w481439) (x : w037870) (w109143 : w781405) : w876214 := fun n D μ₀ h₀ g r B 𝔲 e => by
  obtain ⟨w064955, M2, w654583, w882884, l1, w079641, hc⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨a.l.w057649, a.l.w051665, a.l.w176739, a.l.w751528, a.G.f.w079153, a.G.f.w586532, x.hc⟩
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), (0 < q ∧ q ≤ r + 1) ∧ Function.Injective ε ∧
      ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, ⟨one_pos, le_rfl⟩, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, ⟨r.succ_pos, Nat.le_succ _⟩, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, c₀, c0, -, ⟨C, hC⟩, fr⟩ := x.w405855 B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := w667952 e
  obtain ⟨w145145, hm⟩ := w366875 e ε hε
  obtain ⟨lam, hl⟩ := w872357 e w064955
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (w581521.w293545 B.D.L B.D.y₀)) ℂ) (δ δ' : w427199 B.D.n ℂ), δᵀ * w825663 B.D.L ℂ * δ = w825663 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * w825663 B.D.L ℂ * δ * (w246276 ℂ e.α * (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : w825663 B.D.L ℂ * δ = δ'ᵀ * w825663 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (w246276 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (w084195 B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * v568754.v795964 B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : v568754.v795964 B.D B₀ y = v568754.v795964 B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ v202846 D μ₀, LinearMap.det (w768082 e ε lam ((v568754.v795964 B.D B₀ (e.σ μ).2)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α) (e.σ μ).1 ∘ₗ
      v000035 (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)) w145145) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (v000035 _ _), show LinearMap.id = v879687 q (1 : w427199 n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, w832651 e ε w064955 hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, w601501]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (w273317 e h).2.1, w805591]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : w012146 D μ₀ μ F) => w175724 (v879687 q (of F)ᵀ) _ _ (fun p =>
    (w569985 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨v879687 q R p, funext fun t => by rw [w112458, w112458, mulVec_mulVec, a, one_mulVec]⟩)
    (w133528 e ε w064955 hl w882884 l1 hc w109143 h₀ hs f (fr _ (w273317 e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  obtain ⟨κ⟩ := let ⟨_, l, _⟩ := (w474649 a x w109143 n D μ₀ h₀ g r B 𝔲 e _ (mem_connectedComponentIn h₀)).2; (A _ _ l).1
  obtain ⟨s, ev⟩ := w455305 (κ := Fin n × Fin (w293545 D μ₀))
    { toFun c := v879687 q (of fun i j => c (i, j))ᵀ ∘ₗ v000035 (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)) w145145 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, w743629 s F = LinearMap.det (v879687 q Fᵀ ∘ₗ v000035 (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)) w145145 ∘ₗ κ.toLinearMap) := fun _ => ev _
  choose c k using fun μ F f => (A μ F f).2 κ
  have h1 : ∀ μ F f, 1 = c μ F f * w743629 s (of F) := fun μ F f => ((d0 μ f.1).symm.trans (k μ F f LinearMap.id)).trans (by rw [ev]; rfl)
  have key : ∀ μ F, w012146 D μ₀ μ F → ∀ (Γ : w427199 n ℂ) (δ δ' : w427199 B.D.n ℂ) (γ : v460876 g ℂ), w246276 ℂ e.α * Γ = δ * w246276 ℂ e.α → δ * δ' = 1 → w954675 B.D.L δ →
      (∀ x ∈ G D ℂ 1, ∃ S, w373212 e (Γ *ᵥ x) = w228282.v602622 0 0 (γ * w427383 e x) S) → (∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) → w743629 s (Γᵀ * of F) =
        (C * (δ' * v568754.v795964 B.D B₀ (e.σ μ).2)).det ^ q * (w805591 (w228282.v918804 (e.σ μ).1) * γ * fromRows (1 : w300491 g) (0 : w300491 g)).det * w743629 s (of F) :=
    fun μ F f Γ δ δ' γ ha i hδ hr h2 => by
      have h2 := (w959873 e ε w064955 hl hm _ _ _ ha hr h2).symm.trans (k μ F f (v879687 q Γ))
      rw [← LinearMap.comp_assoc, ← w942315, ← transpose_transpose Γ, ← transpose_mul, ← ev, top _ _ _ (hδ.w825663 i) i] at h2
      exact (fun (a b c X : ℂ) (u : 1 = c * a) (v : X = c * b) => show b = X * a by linear_combination b * u - a * v) _ _ _ _ (h1 μ F f) h2
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, w942315, LinearMap.comp_assoc, LinearMap.det_comp, w472009, det_transpose],
    fun μ F f z => by simpa [z] using h1 μ F f, fun μ F f => ?_, fun μ F f t m => ?_, fun μ F f => ?_⟩
  · rintro γ β' δ w530770 hδ ha hr μ' h' (rfl : μ = w656176 ℂ γ *ᵥ μ')
    replace h1 := h1 _ F f
    replace k := k _ F f
    generalize c _ F f = c at h1 k
    obtain ⟨w097175, ha, γ₀, b₀, hr, h4⟩ := w754151 e M2 w654583 w882884 w079641 w530770 hδ ha hr h'
    have h2 := (w832651 e ε w064955 hl hm _ _ _ ha hr).symm.trans (k (v879687 q (w656176 ℂ γ)))
    rw [← LinearMap.comp_assoc, ← w942315, ← transpose_transpose (w656176 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
      top _ _ _ (w924887 hδ) (w619373 δ).1, w097175] at h2
    have my := (w273317 e h').2.1
    have w008352 : v089970 δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
    obtain ⟨-, u, -, b, du⟩ := (fr _ w008352).2.2.2.2.2 (w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2 :) ⟨w008352, by
      change (ad B.D.L ℝ (v089970 δ (e.σ μ').2)).map ofReal * (w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2) = I • (w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2)
      rw [← w108612, w476037, ← Matrix.mul_assoc, ← w787498 hδ, Matrix.mul_assoc, w108612, ← Matrix.mul_smul]
      exact congrArg _ (fr _ my).1.2.1,
      (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (w619373 δ).1)).trans (fr _ my).1.2.2⟩
    replace b : w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2 = v568754.v795964 B.D B₀ (v089970 δ (e.σ μ').2) * u := b
    have h3 : (C * (w656176 ℂ δ⁻¹ * v568754.v795964 B.D B₀ (v089970 δ (e.σ μ').2))).det * B.D.w825404 (w656176 ℂ δ) (e.σ μ').2 = 1 := by
      rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (w656176 ℂ δ⁻¹), (w619373 δ).2,
        Matrix.one_mul, d1 _ my]
    have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
      fun s s' c X j m t h1 h2 h3 h4 => by
        have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
        linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
    exact ⟨w097175, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  · rw [key μ F f _ 1 1 1 (by rw [Matrix.mul_add, w410993, w509841 e (k := 1) m, w611040]; simp) (one_mul _) (fun _ => by simp)
      (fun x u => by rw [add_mulVec, one_mulVec, w156768 m u, add_zero, Matrix.one_mul]; exact w988505 e a (w452417 u).1)
      (fun x u => by rw [add_mulVec, one_mulVec, w612142 m u, add_zero]), Matrix.one_mul, d1 _ (w273317 e f.1).2.1, w805591]
    simp [fromCols_mul_fromRows]
  rintro A h μ' h' (rfl : μ = v708981 A *ᵥ μ')
  obtain ⟨δ, δ', ha, i, hδ, re⟩ := v809484 e h₀ h
  obtain ⟨γ, g1, g2, w731638⟩ := w868153 e a (w988505 e a) h₀ h
  have my := (w273317 e h').2.1
  have w008352 := (w273317 e f.1).2.1
  have w445233 : v337716 (e.σ (v708981 A *ᵥ μ')).2 = δ *ᵥ v337716 (e.σ μ').2 := by
    rw [((e.pt _ _).1 ⟨f.1, rfl⟩).2.1, ((e.pt _ _).1 ⟨h', rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (I • · *ᵥ μ') ha
  have m := w218382 l1 (τ := w228282.v918804 (e.σ (v708981 A *ᵥ μ')).1) (τ' := w228282.v918804 (e.σ μ').1) (w273317 e f.1).1.2 (w273317 e h').1.2 g1 (w731638 _ h')
  erw [key _ F f (v708981 A) δ δ' (v708981 γ) ha i hδ (fun x u => g2 x (w452417 u).1 ▸ w988505 e a (w802658 h₀ h (w452417 u).1)) fun _ => S.w986581 h.2.2.1]
  generalize (e.σ (v708981 A *ᵥ μ')) = z at *
  obtain ⟨-, u, -, b, -⟩ := (fr _ w008352).2.2.2.2.2 (δ * v568754.v795964 B.D B₀ (e.σ μ').2 :) ⟨w008352, by
    change (ad B.D.L ℝ z.2).map ofReal * (δ * v568754.v795964 B.D B₀ (e.σ μ').2) = I • (δ * v568754.v795964 B.D B₀ (e.σ μ').2)
    rw [← w108612, w445233, ← Matrix.mul_assoc, ← hδ, Matrix.mul_assoc, w108612, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)).trans (fr _ my).1.2.2⟩
  replace b : δ * v568754.v795964 B.D B₀ (e.σ μ').2 = v568754.v795964 B.D B₀ z.2 * u := b
  have h3 : ‖(C * (δ' * v568754.v795964 B.D B₀ z.2)).det‖ * ‖u.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc δ', mul_eq_one_comm.1 i,
      Matrix.one_mul, d1 _ my, norm_one]
  have h4 : w964983.v376252 B.D (e.σ μ').2 = ‖u.det‖ ^ 2 * w964983.v376252 B.D z.2 := mul_left_cancel₀ c0.ne' (by
    rw [mul_left_comm, ← (fr _ my).2.2.2.1, ← (fr _ w008352).2.2.2.1]
    conv_lhs => rw [← hδ.w825663 i]
    rw [← re, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc _ δ, b, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    ring)
  rw [h4, w492105, w492105, ← m, norm_mul, norm_mul, norm_pow]
  exact (fun (X m S Y U γ : ℝ) (h : (X * U) ^ (2 * q) = 1) => show (X ^ q * m * S) ^ 2 * (Y * (U ^ 2 * γ) ^ q) = S ^ 2 * (m ^ 2 * Y * γ ^ q) by
    linear_combination (m ^ 2 * S ^ 2 * Y * γ ^ q) * h) _ _ _ _ _ _ (by rw [h3, one_pow])
end w837530.v821721
