import P.M56325
import P.M12430
import P.M94415
import P.M07810

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w581521.L w581521.w260135 Polynomial
open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem w025905 {n : ℕ} (ρ : w295602 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {K : Type} [Field K] [CharZero K]
    (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K) (h : ∀ x, w693447 K (f x) = f' (w693447 K x))
    (x : w295602 n K) : w541791 (f.toLinearMap ∘ₗ ρ) K x = f' (w541791 ρ K x) := by
  simp only [w541791, Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _)
theorem v687630 {X A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : X → A)
    (p : FreeAlgebra ℂ X) : FreeAlgebra.lift ℂ (fun x => f (g x)) p = f (FreeAlgebra.lift ℂ g p) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (g := f.comp (FreeAlgebra.lift ℂ g)) (funext fun x => by simp)) p
abbrev v720774 (K : Type) [CommRing K] := v231836 (Equiv.refl (ι × Fin 2)) K
theorem w263080 : ∃ i : Matrix (ι × Fin 2) (ι × Fin 2) ℚ, i * i = -1 ∧ iᵀ = -i ∧
    (∀ (K : Type) [Field K] [CharZero K] x, w693447 K i * v720774 K x = v720774 K x * w693447 K i) ∧
    ∀ (c : ℂ) x, (1 + c • w693447 ℂ i) * v720774 ℂ x = 0 → x = 0 := by
  have q : ∀ (K : Type) [Field K] [CharZero K], w693447 K ((1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0]) =
      (1 : Matrix ι ι K) ⊗ₖ w693447 K !![0, -1; 1, 0] := fun K _ _ => by
    ext a b; by_cases h : a.1 = b.1 <;> simp [one_apply, h]
  have n : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix ι ι ℚ) ⊗ₖ (-w) = -((1 : Matrix ι ι ℚ) ⊗ₖ w) := fun w => by ext; simp
  have d : ∀ (K : Type) [Field K] (x : Matrix ι ι K), v720774 K x = x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := fun _ _ _ => rfl
  refine ⟨(1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0], ?_, ?_, fun K _ _ x => ?_, fun c x h => ?_⟩
  · rw [← mul_kronecker_mul, mul_one, ← one_kronecker_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [w122443, transpose_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [q, d, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · rw [add_mul, one_mul, smul_mul_assoc, q, d, ← mul_kronecker_mul, one_mul, mul_one] at h
    ext a b
    simpa using congrFun (congrFun h (a, 0)) (b, 0)
end
variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n}
structure w682678 (y : w295602 D.n ℝ) (U : w508236 D.n) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : w295602 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
    (i S : Matrix ι ι ℚ) (J : Matrix ι ι ℝ) : Prop where
  w109547 : D.v970510 U y
  inj : Set.InjOn ρ U
  w059037 : ∀ x ∈ U, (ρ x)ᵀ * S + S * ρ x = 0 ∧ i * ρ x = ρ x * i ∧ ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  im : i * i = -1 ∧ iᵀ * S + S * i = 0
  w040329 : J * J = -1 ∧ (-(w693447 ℝ S * J)).PosDef ∧ ∀ x ∈ w398963 U, J * w541791 ρ ℝ x - w541791 ρ ℝ x * J = (2 : ℝ) • w541791 ρ ℝ (ad D.L ℝ y *ᵥ x)
  un : ∀ m (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ), w060384 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • w693447 ℂ i) *
    FreeAlgebra.lift ℂ (fun x : U => w693447 ℂ (ρ x)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (v337716 (w729349 x))) p = 0
  mem : ∀ a ∈ w398963 U, y - a ∈ w398963 (D.w481399 U) → J ∈ Algebra.adjoin ℝ {w541791 ρ ℝ a, w693447 ℝ i}
theorem w682678.w316179 {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : w295602 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i S : Matrix ι ι ℚ}
    {J : Matrix ι ι ℝ} (h : w682678 y U ρ i S J) {G : ℕ} (E : w725258 S G) :
    ∃ τ, w810138.w040329 τ = E.Ψ ℝ J ∧ w265173 y U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) τ (E.Ψ ℚ i) := by
  obtain ⟨τ, t1, t2⟩ := v749107 (by rw [← map_mul, h.w040329.1, map_neg, map_one]) (E.pos J h.w040329.2.1)
  have x := w025905 ρ _ _ (E.map ℝ)
  refine ⟨τ, t2, ⟨h.w109547, t1, fun a b c d e => h.inj b d (E.inj ℚ e), fun a b => ⟨E.sp _ (h.w059037 a b).1, fun c d => ?_⟩,
    w541791 _ ℝ, w356792 _ ℝ, fun a b => ?_⟩, ⟨?_, E.sp _ h.im.2, fun a b => ?_⟩, fun m σ s ε p z => h.un m σ s ε p (E.inj ℂ ?_),
    fun a b c => ?_⟩
  · change E.Ψ ℚ _ = E.Ψ ℚ _ * E.Ψ ℚ _ - E.Ψ ℚ _ * E.Ψ ℚ _
    rw [(h.w059037 a b).2.2 c d, map_sub, map_mul, map_mul]
  · rw [x, x, t2, ← map_mul, ← map_mul, ← map_sub, h.w040329.2.2 a b, map_smul]
  · rw [← map_mul, h.im.1, map_neg, map_one]
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (h.w059037 a b).2.1).trans (map_mul _ _ _))
  · rw [map_zero, map_mul, map_add, map_one, map_smul, ← v687630, ← z]
    simp only [← E.map]; rfl
  · rw [t2, show w260135.ext _ ℝ a = _ from x a, show w810138.toR _ = _ from E.map ℝ i, ← Set.image_pair, ← AlgHom.map_adjoin]
    exact ⟨J, h.mem a b c, rfl⟩

theorem pre (w : w006683) (a2 : w810138.F.w410957) (w924829 : F.w311857) (w485162 : F.w814132) {𝔢 : w508236 D.n} (h : w070497 y U 𝔢) : ∃ m ≤ (D.n + 1) ^ D.n,
    ∃ ρ, ∃ i S S' : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ, ∃ J, w914793 S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ w682678 y U ρ i S J := by
  obtain ⟨-, t, -, -, m₀, σ₀, s₀, i₀⟩ := h
  obtain ⟨m, hm, ρ, v₀, s, c, u⟩ := v003294 (fun _ => w240050.w769822.w223935 a2) t
  have w842588 : Set.InjOn (w541791 ρ ℂ) (v015092 U) := fun x a z b e => i₀ a b (by
    obtain ⟨f, k⟩ := u _ σ₀ s₀
    rw [← k x a, ← k z b]; exact congrArg f (Subtype.ext e))
  have d := ((w485162 D U y).2 t).2.1
  obtain ⟨H, p, hH⟩ := v489398 t.1 d s w842588 w c
  have ce : ∀ a, y - a ∈ w398963 (D.w481399 U) → ∀ x ∈ w398963 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x := fun a b x e => by
    have := w796401.1 b x e
    rwa [w605519, neg_eq_zero, w550753, sub_mulVec, sub_eq_zero, eq_comm] at this
  obtain ⟨a, a1, a0⟩ := (w924829 D U y t.1).2.2.1
  obtain ⟨r, hr⟩ := v484508 t.1 d s w842588 p hH a1 (ce a a0)
  obtain ⟨w630743, w367541⟩ := hr _ rfl
  obtain ⟨i, w674330, w399631, w514551, w532452⟩ := w263080 (ι := Fin m)
  have w293545 : ∀ (K : Type) [Field K] [CharZero K] (x : w427199 m ℚ), w693447 K (v720774 ℚ x) = v720774 K (w693447 K x) := fun K _ _ =>
    w148581 _ _ Rat.cast_zero
  have w804753 := w025905 ρ _ _ (w293545 ℝ)
  have w022695 : v720774 ℝ (w541791 ρ ℝ a * aeval (w541791 ρ ℝ a * w541791 ρ ℝ a) r) = v720774 ℝ (w541791 ρ ℝ a) * aeval (v720774 ℝ (w541791 ρ ℝ a) * v720774 ℝ (w541791 ρ ℝ a)) r := by
    rw [map_mul, ← aeval_algHom_apply, map_mul]
  have w648164 := fun x (k : x * w541791 ρ ℝ a = w541791 ρ ℝ a * x) => w431250 k r
  generalize w541791 ρ ℝ a * aeval (w541791 ρ ℝ a * w541791 ρ ℝ a) r = j at w630743 w367541 w022695 w648164
  obtain ⟨J, w513829⟩ : ∃ J, J = v720774 ℝ j + (1 + v720774 ℝ j * v720774 ℝ j) * w693447 ℝ i := ⟨_, rfl⟩
  have sq : J * J = -1 := w513829 ▸ w594575 (w514551 ℝ j) (by simpa only [map_mul, map_neg] using congrArg (v720774 ℝ) w630743)
    (by rw [← w700150, w674330, ← w035830 ℝ]; exact Matrix.map_neg _ Rat.cast_neg _)
  have b : ∀ x ∈ w398963 U, J * v720774 ℝ (w541791 ρ ℝ x) - v720774 ℝ (w541791 ρ ℝ x) * J = (2 : ℝ) • v720774 ℝ (w541791 ρ ℝ (ad D.L ℝ y *ᵥ x)) ∧
      v720774 ℝ (w541791 ρ ℝ (w178655 D.L y *ᵥ x)) * J = J * v720774 ℝ (w541791 ρ ℝ x) := fun x e => by
    have e1 := w922871 t.1.2.2 x e
    have e2 := w922871 t.1.2.2 _ e1
    have w694113 := w769347 t.1.1 (x := ad D.L ℝ y *ᵥ x) ⟨x, rfl⟩
    obtain ⟨f1, f2⟩ := w367541 _ ⟨e1, x, rfl⟩
    obtain ⟨w207706, w816711⟩ := w367541 _ ⟨e2, _, rfl⟩
    rw [w694113, map_neg] at w207706 w816711
    have w337210 := w648164 _ (eq_comm.1 (sub_eq_zero.1 (by
      rw [← w496653 s a1 (add_mem e e2), ce a a0 _ (add_mem e e2), mulVec_add, w694113, add_neg_cancel, map_zero])))
    have := w708108 (j := v720774 ℝ j) (K := v720774 ℝ (w541791 ρ ℝ (x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (Y := v720774 ℝ (w541791 ρ ℝ (ad D.L ℝ y *ᵥ x)))
      (Z := v720774 ℝ (w541791 ρ ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (by rw [← map_mul, w337210, map_mul]) (w514551 ℝ _) (w514551 ℝ _) (by rw [← map_mul, f1])
      (by rw [← map_mul, f2, map_neg]) (by rw [← map_mul, w207706, map_neg]) (by rw [← map_mul, w816711, neg_neg])
    rwa [← w513829, ← map_sub, ← map_sub, add_sub_cancel_right, ← two_smul ℝ, ← map_add, ← map_add, add_assoc, ← two_smul ℝ,
      ← w076155] at this
  have w487898 : (w693447 ℝ i)ᵀ = -w693447 ℝ i := (congrArg (w693447 ℝ) w399631).trans (Matrix.map_neg _ Rat.cast_neg _)
  have w997307 : w693447 ℝ i * J = J * w693447 ℝ i := by
    have := w514551 ℝ j
    rw [w513829]; linear_combination (norm := noncomm_ring) this + (this * v720774 ℝ j + v720774 ℝ j * this) * w693447 ℝ i
  obtain ⟨S, S', w617143, w020316, w209388, w574720, w251368⟩ := w455305 (insert i (v720774 ℚ '' (ρ '' U))) (w004121 _ p) sq
    (w513829 ▸ w948681 (by
      rw [w731821, ← map_mul, ← map_mul, hH a a1, w076155, ← ce a a0 a a1, w567354, mulVec_zero, smul_zero, add_zero, map_neg,
        neg_add_cancel]) (by rw [w487898, neg_mul, w514551, neg_add_cancel]) (w514551 ℝ _) r w022695)
    (by
      rintro _ (rfl | ⟨_, ⟨x, e, rfl⟩, rfl⟩)
      · rw [w487898, neg_mul, ← mul_assoc, w514551, mul_assoc, w997307, mul_assoc, neg_add_cancel]
      · rw [w293545, w693447, ← w691505, ← mul_assoc, w731821, ← map_mul, hH _ (w663332 e), map_neg, map_mul, neg_mul, mul_assoc,
          (b _ (w663332 e)).2, mul_assoc, neg_add_cancel])
    fun S k => by
      have k' : ∀ g ∈ insert i (v720774 ℚ '' (ρ '' U)), (w693447 ℝ g)ᵀ * w693447 ℝ S + w693447 ℝ S * w693447 ℝ g = 0 := fun g e => by
        have := congrArg (Rat.castHom ℝ).mapMatrix (k g e)
        rwa [map_add, map_mul, map_mul, map_zero] at this
      refine w513829 ▸ w948681 ?_ (k' i (.inl rfl)) (w514551 ℝ _) r w022695
      rw [← w804753]
      exact (w934931 (W := LinearMap.ker ((LinearMap.mulRight ℝ (w693447 ℝ S) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap +
        LinearMap.mulLeft ℝ (w693447 ℝ S)) ∘ₗ w541791 _ ℝ))).2 (fun x e => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, w691505]; exact k' _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩)) a1
  have w168633 : Function.Injective (w693447 (a := Fin m) (b := Fin m) ℝ) := Matrix.map_injective Rat.cast_injective
  refine ⟨m, hm, (v720774 ℚ).toLinearMap ∘ₗ ρ, i, S, S', J, w617143, w020316, w209388, t, fun x e z f o => ?_,
    fun x e => ⟨w574720 _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩), w514551 ℚ _, fun z f => ?_⟩, ⟨w674330, w574720 _ (.inl rfl)⟩,
    ⟨sq, w251368, fun x e => by rw [w804753, w804753, (b x e).1]⟩, fun m' σ o ε q k => ?_, fun a' e f => ?_⟩
  · have := w842588 (w318149.2 (w663332 e)) (w318149.2 (w663332 f)) (by rw [w572096, w572096, w356792, w356792, w560171 _ (fun _ => 0) o])
    rw [w572096, w572096] at this
    exact funext fun l => Rat.cast_injective (congrFun this l)
  · change v720774 ℚ (ρ _) = v720774 ℚ (ρ x) * v720774 ℚ (ρ z) - v720774 ℚ (ρ z) * v720774 ℚ (ρ x)
    rw [← map_mul (v720774 ℚ), ← map_mul (v720774 ℚ), ← map_sub]
    have := w496653 s (w663332 e) (w663332 f)
    rw [w412362, w691505, w691505, w691505, ← w700150, ← w700150, ← Matrix.map_sub _ Rat.cast_sub] at this
    rw [w168633 this]
  · obtain ⟨f, l⟩ := u _ σ o
    let g : U → Algebra.adjoin ℂ (w541791 ρ ℂ '' v015092 U) := fun x => ⟨_, Algebra.subset_adjoin ⟨_, w318149.2 (w663332 x.2), rfl⟩⟩
    have : FreeAlgebra.lift ℂ g q = 0 := Subtype.ext (w532452 (ε • I) _ (by
      rw [← k, ← Subalgebra.val_apply, ← v687630, ← v687630]
      congr 3; ext1 x
      exact ((w293545 ℂ _).trans (congrArg _ ((congrArg _ (w572096 _)).trans (w356792 ρ ℂ _)).symm)).symm))
    rw [← map_zero f, ← this, ← v687630]
    simp only [g, l _ (w318149.2 (w663332 (Subtype.prop _)))]
  · obtain rfl : a' = a := sub_eq_zero.1 (w323419 t.1 d (sub_mem e a1) fun x k _ _ => by
      rw [w519622, w605519, w550753, sub_mulVec, ce a a0 x k, ce a' f x k]; simp)
    have h1 := Algebra.subset_adjoin (R := ℝ) (s := {v720774 ℝ (w541791 ρ ℝ a'), w693447 ℝ i}) (.inl rfl)
    have h2 := mul_mem h1 (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem h1 h1)) (aeval_mem_adjoin_singleton ℝ _ (p := r)))
    rw [w804753, w513829, w022695]
    exact add_mem h2 (mul_mem (add_mem (one_mem _) (mul_mem h2 h2)) (Algebra.subset_adjoin (.inr rfl)))

theorem v029958 (w : w006683) (a2 : w810138.F.w410957) (w924829 : F.w311857) (w485162 : F.w814132) : w310641 := fun D => ⟨4 * ((D.n + 1) ^ D.n * 2),
  fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, w617143, w020316, w209388, p⟩ := pre w a2 w924829 w485162 h
    obtain ⟨E, -⟩ := v602423 S S' w617143 w020316 w209388
    obtain ⟨τ, -, u⟩ := p.w316179 E
    obtain ⟨r, c⟩ := w219048 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩

end w581521.w418758
