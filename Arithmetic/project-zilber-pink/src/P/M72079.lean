import P.M98444

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w738394
open Matrix Complex w581521 w581521.L w175273.S w892357
open w810138 (w613553 v460876 w300491 w238469 w805591 w073643)
open w228282 (v602622 w601501 w772616 w599178 w819929 w867821 w907858 w781981 w694113 v708981)
variable {n g r k : ℕ} {D : w194980 n} {μ₀ μ x y s s' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)

section
variable (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D)
include w109143 h₀
theorem w298229 {F F' : w196953 D μ₀} (f : w012146 D μ₀ μ F) (f' : w012146 D μ₀ μ F') :
    ∃ u : w427199 (w293545 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u := by
  have k : ∀ {F F' : w196953 D μ₀}, w012146 D μ₀ μ F → w012146 D μ₀ μ F' → ∃ (R : Matrix (Fin n) (Fin (w293545 D μ₀)) ℂ) (u : w427199 (w293545 D μ₀) ℂ),
      (of F)ᵀ * R = 1 ∧ of F' = of F * u := fun {F F'} f f' => by
    obtain ⟨R, a⟩ := w569985 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)
    refine ⟨R, ((of F')ᵀ * R)ᵀ, a, transpose_injective (w231635 fun x => ?_)⟩
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, w543323 w109143 h₀ f',
      ← w543323 w109143 h₀ f, mulVec_sub, mulVec_mulVec ((of F)ᵀ *ᵥ x), a, one_mulVec, sub_self]
  obtain ⟨R, u, a, b⟩ := k f f'
  obtain ⟨-, u', -, b'⟩ := k f' f
  replace a := congrArg transpose a
  rw [transpose_mul, transpose_transpose, transpose_one] at a
  exact ⟨u, (isUnit_det_of_right_inverse (B := u') (by
    rw [← one_mul u, ← a, Matrix.mul_assoc Rᵀ, ← b, Matrix.mul_assoc, ← b'])).ne_zero, b⟩
theorem w136555 (h : μ ∈ v202846 D μ₀) : ∃ F, w012146 D μ₀ μ F := by
  have : Module.finrank ℂ (LinearMap.ker (ad D.L ℂ μ + 1)ᵀ.mulVecLin) = w293545 D μ₀ := by
    have a := (ad D.L ℂ μ + 1)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have b := v857391 w109143 h₀ h
    rw [← rank_transpose] at b
    rw [Module.finrank_fin_fun] at a
    unfold rank at b
    omega
  let b := Module.finBasisOfFinrankEq ℂ _ this
  refine ⟨fun i j => (b j).1 i, h, Matrix.ext fun i j => eq_neg_of_add_eq_zero_left ?_, (rank_transpose _).symm.trans
    ((LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _))⟩
  have : ∀ z, (ad D.L ℂ μ + 1)ᵀ *ᵥ z = 0 → (ad D.L ℂ μ)ᵀ *ᵥ z + z = 0 := fun z a => by
    rwa [transpose_add, transpose_one, add_mulVec, one_mulVec] at a
  exact congrFun (this _ (b j).2) i
theorem w871521 (w882884 : w781981) (hc : Lie.w725101) (w405855 : v568754.w640954) (h : μ ∈ v202846 D μ₀) :
    ∃ L : Matrix (Fin n) (Fin (w293545 D μ₀)) (MvPolynomial (w228282.v297605 (g + r) ⊕ Fin B.D.n) ℂ),
      w012146 D μ₀ μ (L.map (MvPolynomial.eval (v811181 (e.σ μ))) :) ∧ ∀ ν ∈ v202846 D μ₀,
        (ad D.L ℂ ν)ᵀ * L.map (MvPolynomial.eval (v811181 (e.σ ν))) = -L.map (MvPolynomial.eval (v811181 (e.σ ν))) := by
  obtain ⟨B₀, _, _, _, -, -, -, fr⟩ := w405855 B.D
  obtain ⟨F, f⟩ := w136555 w109143 h₀ h
  let T := fun c : w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ => (of fun i j => c (.inl (i, j)) : w300491 (g + r))
  let N := fun c : w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ => fromRows ((B.D.e2 (c ∘ .inr) * of B₀)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α)
    (of fun (p : w228282.v297605 (g + r)) a => Y e (T c) (Pi.single a 1) p.1 p.2)
  have ap : ∀ ν x, N (v811181 (e.σ ν)) *ᵥ x = Sum.elim (((v568754.v795964 B.D B₀ (e.σ ν).2)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α) *ᵥ x)
      fun p => Y e (e.σ ν).1 x p.1 p.2 := fun ν x => (fromRows_mulVec _ _ _).trans (congrArg _ (funext fun p => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  have n0 : ∀ ν ∈ v202846 D μ₀, N (v811181 (e.σ ν)) * (ad D.L ℂ ν + 1) = 0 := fun ν m => w231635 fun z => by
    have : (v568754.v795964 B.D B₀ (e.σ ν).2)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α * (ad D.L ℂ ν + 1) = 0 := w443470 e m (fr _ (w273317 e m).2.1).1
    rw [← mulVec_mulVec, ap, mulVec_mulVec, this, w726020 e w882884 m]
    ext (i | i) <;> simp
  obtain ⟨k, hk⟩ := v236714 (toLin' (of F)ᵀ) (toLin' (N (v811181 (e.σ μ)))) fun x z => by
    obtain ⟨x', w, a, rfl⟩ := split e w882884 h x
    rw [toLin'_apply, mulVec_add, mulVec_mulVec, n0 μ h, zero_mulVec, add_zero, ap] at z
    rw [w933500 e (w628211 e w882884 h a (Matrix.ext fun i j => congrFun z (.inr (i, j))))
      (w778277 e h (fr _ (w273317 e h).2.1).1 hc a (funext fun i => congrFun z (.inl i))), zero_add]
    exact (w543323 w109143 h₀ f).2 ⟨w, rfl⟩
  have pa : w508730 fun c : w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ => ad B.D.L ℂ (c ∘ .inr) :=
    (w508730.v957874 (w447472 B.D.L ℂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)).congr fun c => (w945512 _).symm
  have w855738 : w508730 fun c : w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ => B.D.e2 (c ∘ .inr) :=
    (((w508730.k 1).add pa).add ((w508730.k ((2 : ℂ)⁻¹ • 1)).mul (pa.mul pa))).congr fun c => by rw [w063846.e2, smul_one_mul, pow_two]
  have w066048 : w508730 fun c => w805591 (T c) := .w536605 (by
    rintro i (j | j)
    exacts [⟨.C ((1 : w300491 _) i j), fun _ => MvPolynomial.eval_C _⟩, ⟨-.X (.inl (i, j)), fun _ => by simp [w805591, T]⟩])
  have w391192 : w508730 fun c => w073643 (T c) := .w536605 (by
    rintro (i | i) j
    exacts [⟨.X (.inl (i, j)), fun _ => MvPolynomial.eval_X _⟩, ⟨.C ((1 : w300491 _) i j), fun _ => MvPolynomial.eval_C _⟩])
  have w069785 : w508730 N := .w536605 (by
    rintro (i | p) a
    exacts [(((w855738.mul (.k (of B₀))).v159054.mul (.k (w825663 B.D.L ℂ))).mul (.k (w246276 ℂ e.α))).w830172 i a,
      ((w066048.mul (.k (w373212 e (Pi.single a 1)))).mul w391192).w830172 p.1 p.2])
  obtain ⟨L, hL⟩ := ((w508730.k (LinearMap.toMatrix' k)).mul w069785).v159054
  refine ⟨L, ?_, fun ν m => ?_⟩
  · have : (of F)ᵀ = LinearMap.toMatrix' k * N (v811181 (e.σ μ)) := w231635 fun x => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact hk x
    rw [hL]; beta_reduce; rw [← this]; exact f
  · have := n0 ν m
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_zero_iff_eq_neg] at this
    rw [hL, ← transpose_mul, Matrix.mul_assoc, this, Matrix.mul_neg, transpose_neg]
end
theorem w375114 {a b E : Type} [Fintype a] [Fintype b] [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : Matrix a b ℂ →ₗ[ℂ] E) :
    ∃ K, 0 ≤ K ∧ ∀ m : Matrix a b ℝ, ‖Λ (v708981 m)‖ ≤ K * ∑ i, ∑ j, |m i j| := by
  classical
  refine ⟨∑ p : a × b, ‖Λ (single p.1 p.2 1)‖, by positivity, fun m => ?_⟩
  rw [matrix_eq_sum_single (v708981 m), map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← mul_one (v708981 m i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun p : a × b => ‖Λ (single p.1 p.2 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (i, j))) (norm_real _).le (norm_nonneg _) (by positivity)
theorem w889286 (h : s ∈ G D ℂ k) : re ∘ s ∈ G D ℝ k ∧ im ∘ s ∈ G D ℝ k := by
  rw [w306240, ← w157042 ofRealHom] at h
  refine ⟨w306240.2 (funext fun i => ?_), w306240.2 (funext fun i => ?_)⟩
  · simpa [mulVec, dotProduct] using congrArg re (congrFun h i)
  · simpa [mulVec, dotProduct] using congrArg im (congrFun h i)
theorem w986581 {a : w427199 n ℝ} (h : w323984 D μ₀ a) (m : s ∈ G D ℂ 2) : a.map ofReal *ᵥ s = s := by
  rw [w923417 s, mulVec_add, mulVec_smul, ← w801708, ← w801708, h.2.2.1 _ (w889286 m).1, h.2.2.1 _ (w889286 m).2]
theorem w458825 (t : w295602 n ℝ) : (1 + ad D.L ℝ t).map ofReal = 1 + ad D.L ℂ (v337716 t) := by
  rw [Matrix.map_add _ ofReal_add, Matrix.map_one _ ofReal_zero ofReal_one, w108612]
theorem w193516 (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D) {t : w295602 n ℝ} (m : t ∈ G D ℝ 2) : w323984 D μ₀ (1 + ad D.L ℝ t) := by
  have c : v337716 t ∈ G D ℂ 2 := w498036 ofRealHom m
  refine ⟨(isUnit_det_of_right_inverse (w115207 m).2).ne_zero, (w115207 m).1, fun s q => by
    rw [add_mulVec, one_mulVec, w612142 m q, add_zero], ?_⟩
  rw [w458825]
  exact (Set.image_subset_iff.2 fun μ q => ((w109143 n D μ₀ h₀).2.1 μ q).1 _ c).antisymm fun μ q =>
    ⟨_, ((w109143 n D μ₀ h₀).2.1 μ q).1 _ (neg_mem c), (mulVec_mulVec _ _ _).trans (by rw [(w115207 c).2, one_mulVec])⟩
theorem w011009 {m : ℕ} (t : w295602 m ℝ) : star (v337716 t) = v337716 t := funext fun _ => conj_ofReal _
section
variable (w064955 : w819929) (w882884 : w781981) (l1 : w810138.v804937)
include w064955 w882884 l1
theorem w476996 (h : μ ∈ v202846 D μ₀) : w373212 e (ad D.L ℂ μ *ᵥ star μ) = v602622 0 0 0 ((2 * I) • v708981 ((w228282.w833695 (e.σ μ).1).map im)) ∧
    ad D.L ℂ μ *ᵥ star μ ∈ G D ℂ 2 := by
  have a : w246276 ℂ e.α *ᵥ ad D.L ℂ μ *ᵥ star μ = 0 := by
    rw [w241923, show w246276 ℂ e.α *ᵥ star μ = star (w246276 ℂ e.α *ᵥ μ) by ext; simp [w246276, mulVec, dotProduct], (w273317 e h).2.2.1, star_smul,
      w011009, w758509, smul_mulVec, mulVec_smul, w567354, smul_zero, smul_zero]
  refine (and_iff_left_of_imp fun b => inj e ((w021946 e w064955 w728920 b).trans ?_) ?_).2 ?_
  · rw [map_smul, b, w658901 _ _ _ _ w064955]; simp
  · rw [W, w241923, mulVec_smul, a, mulVec_zero, smul_zero]
  have c : -(2 * I) • w373212 e (star μ) = (w228282.w779923 (e.σ μ).1).map (starRingEnd ℂ) := by
    rw [(w273317 e h).2.2.2]; ext; simp [w373212, Fintype.linearCombination_apply, Matrix.sum_apply, w228282.toC, map_ofNat]
  refine smul_right_injective _ w932084 (smul_right_injective _ (neg_ne_zero.2 w932084) ?_)
  have p := w516401 e l1 h
  have q := (w882884 g r _ (w273317 e h).1).2.2.1
  beta_reduce
  rw [← w626879 e h, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, c, w658901 _ _ _ _ w064955, w658901 _ _ _ _ w064955]
  generalize (e.σ μ).1 = T at *
  have q' : (w228282.w779923 T).map (starRingEnd ℂ) = v602622 (-I) (v708981 (w810138.w040329 (w228282.v918804 T))) (-I • v708981 (w228282.w340883 T) - v708981 (w810138.w040329 (w228282.v918804 T) * w228282.w340883 T))
      (-(2 * I) • (w228282.w833695 T - (2 * I) • v708981 ((w228282.w833695 T).map im)) - (2 : ℂ)⁻¹ • v708981 (w601501 (w228282.w340883 T) (w810138.w040329 (w228282.v918804 T) * w228282.w340883 T))) := by
    rw [q, w728194, conj_I]
    congr 1 <;> ext i j <;> simp [v708981, map_ofNat]
    linear_combination (norm := (push_cast; ring1)) -sub_conj (w228282.w833695 T i j)
  rw [q', q, ((w064955 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p, show v708981 (w601501 _ _) = w601501 (v708981 _) (v708981 _) from w448506 ofRealHom _ _,
    show v708981 (w810138.w040329 (w228282.v918804 T) * w228282.w340883 T) = v708981 _ * v708981 _ from w985619 _ _]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
  · simp only [w601501, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]; module
theorem w325638 (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D) : ∃ (l : v460876 (g + r) ℂ × w295602 B.D.n ℂ →ₗ[ℂ] w295602 n ℂ) (C : ℝ), ∀ μ ∈ v202846 D μ₀,
    μ = l (w228282.w779923 (e.σ μ).1, v337716 (e.σ μ).2) ∧ ∃ a t, w323984 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • v337716 t ∧
      ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(w228282.w833695 (e.σ μ).1 i j).im|) ∧ ∀ F, w012146 D μ₀ μ₀ F → w012146 D μ₀ (a.map ofReal *ᵥ μ₀)
        ((a⁻¹.map ofReal)ᵀ * of F :) ∧ w012146 D μ₀ μ ((1 + ad D.L ℂ (-(I • v337716 t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :) := by
  obtain ⟨l, hl⟩ := (LinearMap.prod ((2 * I) • w373212 e) (I • (w246276 ℂ e.α).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => w933500 e ((smul_eq_zero.1 (congrArg Prod.fst z)).resolve_left w932084)
      ((smul_eq_zero.1 (congrArg Prod.snd z)).resolve_left I_ne_zero))
  replace hl : ∀ x, l ((2 * I) • w373212 e x, I • w246276 ℂ e.α *ᵥ x) = x := LinearMap.congr_fun hl
  let E : w599178 r ℂ →ₗ[ℂ] v460876 (g + r) ℂ :=
    { toFun S := v602622 0 0 0 ((2 * I) • S)
      map_add' _ _ := by simp [w947368 _ _ _ _ w064955]
      map_smul' t _ := by simp [w658901 _ _ _ _ w064955, smul_comm t] }
  let Λ := l ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ E
  obtain ⟨K, K0, hK⟩ := w375114 Λ
  have m₀ : μ₀ ∈ v202846 D μ₀ := mem_connectedComponentIn h₀
  have nu : ∀ ν ∈ v202846 D μ₀, ∀ s ∈ G D ℂ 2, (1 + ad D.L ℂ s) *ᵥ ν = ν + s := fun ν m s q => by
    rw [add_mulVec, one_mulVec, w605519, v310244 e w882884 m w064955 l1 q, neg_neg]
  refine ⟨l, K + ‖Λ (v708981 ((w228282.w833695 (e.σ μ₀).1).map im))‖, fun μ h => ⟨?_, ?_⟩⟩
  · rw [(w273317 e h).2.2.2, ((e.pt μ _).1 ⟨h, rfl⟩).2.1]; exact (hl μ).symm
  obtain ⟨a, t, p, q, o⟩ : ∃ a t, w323984 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • v337716 t := by
    obtain ⟨a, s, p, q, o⟩ := ((w109143 n D μ₀ h₀).2.1 μ h).2.1
    refine ⟨_, _, ((w109143 n D μ₀ h₀).1 _ _ (w193516 w109143 h₀ (w889286 q).1) p).1, (w889286 q).2, ?_⟩
    rw [w985619, w458825, ← mulVec_mulVec, nu _ (p.2.2.2.subset ⟨_, m₀, rfl⟩) (v337716 _) (w498036 ofRealHom (w889286 q).1), add_assoc, ← w923417, o,
      ← mulVec_mulVec, nu _ m₀ _ q, mulVec_add, w986581 p q]
  have m : a.map ofReal *ᵥ μ₀ ∈ v202846 D μ₀ := p.2.2.2.subset ⟨_, m₀, rfl⟩
  have c : v337716 t ∈ G D ℂ 2 := w498036 ofRealHom q
  refine ⟨a, t, p, q, o, ?_, fun F f => ⟨w697000 (w219173 p) f m, ?_⟩⟩
  swap
  · rw [← nu _ m _ (Submodule.smul_mem _ I c)] at o
    subst o
    exact w697000 (w115207 (Submodule.smul_mem _ I c)) (w697000 (w219173 p) f m) h
  have z : (2 * I) • v337716 t = ad D.L ℂ μ *ᵥ star μ - ad D.L ℂ μ₀ *ᵥ star μ₀ := by
    have b := v310244 e w882884 m w064955 l1 c
    rw [← w986581 p (w476996 e w064955 w882884 l1 m₀).2, (w219173 p).1.w059037, show a.map ofReal *ᵥ star μ₀ = star (a.map ofReal *ᵥ μ₀) by
      ext; simp [mulVec, dotProduct], o]
    generalize a.map ofReal *ᵥ μ₀ = ν at b ⊢
    have b' : ad D.L ℂ (v337716 t) *ᵥ star ν = v337716 t := by
      rw [show ad D.L ℂ (v337716 t) *ᵥ star ν = star (ad D.L ℂ (v337716 t) *ᵥ ν) by rw [w108612]; ext; simp [mulVec, dotProduct], w605519, b,
        neg_neg, w011009]
    simp only [star_add, star_smul, w011009, w512220, w758509, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, b, b', w567354,
      star_def, conj_I]
    module
  have w : v337716 t = Λ (v708981 ((w228282.w833695 (e.σ μ).1).map im)) - Λ (v708981 ((w228282.w833695 (e.σ μ₀).1).map im)) := by
    rw [← hl (v337716 t), w509841 e c, smul_zero, ← map_smul, z, map_sub, (w476996 e w064955 w882884 l1 h).1, (w476996 e w064955 w882884 l1 m₀).1, ← map_sub]
    exact congrArg (fun X => l (X, 0)) (map_sub E _ _).symm
  have b : ‖t‖ ≤ ‖v337716 t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_real _).ge.trans (norm_le_pi_norm (v337716 t) i)
  have w747348 := hK ((w228282.w833695 (e.σ μ).1).map im)
  have w583709 : 0 ≤ ∑ i, ∑ j, |(w228282.w833695 (e.σ μ).1 i j).im| := by positivity
  simp only [map_apply] at w747348
  rw [w] at b
  nlinarith [b.trans (norm_sub_le _ _), mul_nonneg (norm_nonneg (Λ (v708981 ((w228282.w833695 (e.σ μ₀).1).map im)))) w583709]
end
end w175273.w738394
