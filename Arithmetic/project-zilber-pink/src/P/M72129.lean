import P.M80079

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
variable {n m r : ℕ} {L : w148367 n} {L' : w148367 m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : w295602 m ℝ}
theorem w811135 {e f : Fin r → w295602 n ℂ} {c : Fin r → ℂ} (t : w279396 L E A e f c) (cm : w296332 E) (w133764 : w661643 A ∧ 0 < r) (F : w890150 L E e f) {J : w295602 n ℝ} {μ : w509195 → Fin r → ℤ}
    (h : ∀ σ i, B L (v337716 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ w492572 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : w290982 L J E A ⊤, P.v359527 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have w504903 : ∀ x, x ∈ v015092 (⊤ : w508236 n) := fun x => w101330.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, w133764, fun i => ⟨t.e0 i, fun k => ⟨t.w470490 i k, t.w187845 i k⟩, t.w302158 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.w160708 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => w504903 _, fun _ _ => w504903 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => w555336 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.v785579]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w247127 w187560 σ i j => (F σ).elim
    (fun p => w418082 w247127 w187560 (w073974 (t.w670427 cm p (w706950 i)) (w706950 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : v921748 E σ (.refl ℂ)
  · rcases v921748.v224196 cm p.symm with k | k
    · rw [((t.w470490 i).w059037 (t.w187845 i)).congr k]; exact t.v674267 i j
    · rw [((t.w470490 i).w059037 (t.w187845 i)).conj k, show S w391106 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.v156606 i, map_neg, LinearMap.neg_apply, t.v674267, neg_zero]
  · exact t.w067924 F p (w073974 (w706950 i) (w582439 i)) (w073974 (w706950 j) (w582439 j))
theorem w980747 {Λ : Submodule ℤ (w295602 m ℂ)} (b : Module.Basis (Fin n) ℤ Λ) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (L : w148367 n) (Θ : Matrix (Fin m) (Fin n) ℂ), (∀ i j, Θ i j = (b j).1 i) ∧ (Function.Injective fun x => Θ *ᵥ v930430 x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ v930430 x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ v930430 x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, v930430, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ v930430 x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ v930430 x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → w427199 n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * w977481 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have w942729 : ∀ x : w295602 n ℂ, Θ * ∑ i, x i • w977481 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [w963047, w758509, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : w427199 n ℤ, Θ * w977481 M = Θ * w977481 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, fun _ _ => rfl, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ v930430 (w i j) = Θ *ᵥ v930430 (-w j i) by
      rw [show v930430 (-w j i) = -v930430 (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, v365672])) k
  · rw [show w977481 (∑ k, c i k j • c k) = ∑ k, v930430 (w i j) k • w977481 (c k) from Matrix.ext fun p q => by
      simp only [w977481, v930430, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show w977481 (c i * c j - c j * c i) = w977481 (c i) * w977481 (c j) - w977481 (c j) * w977481 (c i) from
      Matrix.ext fun p q => by simp [w977481, mul_apply], w942729, hw, w532108, w343292, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [w532108, w532108, mulVec_mulVec y, mulVec_mulVec y, ← w942729]; rfl
def w892023 (π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ) (θ : ℂ) (N : ℕ) : Set (w295602 m ℂ) := {v | ∃ k ≤ N, ∃ j, v = θ ^ k • π (Pi.single j 1)}
theorem w819367 {π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) {N : ℕ}
    (l : (minpoly ℤ θ).natDegree ≤ N) (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (w892023 π θ N))) :
    ∃ (L : w148367 n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : w427199 n ℤ), (∀ i j, Θ i j = (β j).1 i) ∧
      (Function.Injective fun x => Θ *ᵥ v930430 x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ w977481 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ w977481 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (w295602 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (v930430 x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  have le : ∀ M : AddSubgroup (w295602 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (v930430 x) ∈ M) → ∀ v ∈ Submodule.span ℤ (w892023 π θ N), v ∈ M := fun M a v u => by
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨k, -, j, rfl⟩ := b; exact w856003 j ▸ a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have g : ∀ (k : ℕ) x, θ ^ k • π (v930430 x) ∈ Submodule.span ℤ (w892023 π θ N) := fun k x => by
    rw [pi_eq_sum_univ' (v930430 x), map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, smul_comm, v930430, Int.cast_smul_eq_zsmul, ← Polynomial.aeval_X_pow (R := ℤ), ← minpoly.aeval_modByMonic_minpoly,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le _ (minpoly.monic i)).trans l)), Finset.sum_smul]
    refine zsmul_mem (sum_mem fun t u => ?_) _
    rw [smul_assoc]
    exact zsmul_mem (Submodule.subset_span (s := w892023 π θ N) ⟨t, Finset.mem_range_succ_iff.1 u, j, rfl⟩) _
  generalize Submodule.span ℤ (w892023 π θ N) = Λ at β le g
  have cl : ∀ ψ : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (v930430 x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (v930430 x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← w045670]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨L, Θ, z, a, b, c⟩ := w980747 (L' := L') β fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (w856003 j)⟩
  obtain ⟨φ, hφ⟩ := v152324 π fun j => (b _).1 (by simpa only [pow_zero, one_smul, w856003] using g 0 (Pi.single j 1))
  obtain ⟨Ω, w976298⟩ := v152324 (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨L, Θ, φ, Ω, z, a, c, hφ, w976298, fun N e j => le N e _ (d j)⟩
open scoped Classical in
theorem w792679 (a2 : w810138.F.w410957) (h : J ∈ w715738 L') (P : w290982 L' J E' A ⊤) (cm : w296332 E) (t : w279396 L' E A P.e P.f P.c) {π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ}
    (p1 : ∀ x, π x ∈ w492572 L' P.e P.f) (p2 : ∀ w ∈ w492572 L' P.e P.f, π w = w) (w042049 : ∀ x y, B L' (π x) (π y) = B L' x (π y))
    (w182631 : ∀ x y, π (B L' x y) = B L' (π x) (π y)) (w682313 : ∀ σ, v921748 E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x)) {θ : ℂ} (w507880 : θ ∈ E)
    (w010263 : IsIntegral ℤ θ) (w742904 : star θ = θ) (w321930 : ∀ σ ρ : w509195, σ θ = ρ θ → v921748 E σ ρ) {T : Finset w509195} (T1 : ∀ ρ : w509195, ∃ σ ∈ T, σ θ = ρ θ)
    (w074002 : ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ) {N : ℕ} (l : (minpoly ℤ θ).natDegree ≤ N)
    (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (w892023 π θ N))) :
    ∃ (L : w148367 n) (φ : Matrix (Fin n) (Fin m) ℤ) (Θ : Matrix (Fin m) (Fin n) ℂ) (ι : w295602 m ℂ → w295602 n ℂ), ((∀ i j, Θ i j = (β j).1 i) ∧
      (∀ v, (∀ σ, Θ *ᵥ S σ v = 0) → v = 0) ∧ (∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y)) ∧
      (∀ σ x, Θ *ᵥ S σ (w977481 φ *ᵥ x) = π (S σ x)) ∧ ∀ (σ : w509195) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0) ∧
    v200799 L L' φ ∧ w041377 φ *ᵥ J ∈ w715738 L ∧ (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : w427199 n ℚ) (x : w295602 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P' : w290982 L (w041377 φ *ᵥ J) E A ⊤, P'.v359527 ∧ P'.μ = P.μ ∧ P'.e = ι ∘ P.e ∧ P'.f = ι ∘ P.f := by
  obtain ⟨L, Θ, φ, Ω, hβ, inj, hm, hφ, w976298, ind⟩ := w819367 w182631 w010263 l β
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (v467982 a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have w720762 := v467982 a2 inj
  have w484739 : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (w534255 (ind (w492572 L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : w509195, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (v930430 x) by
      rw [w768669, map_pow, a, ← w682313 σ (w321930 _ _ a), w536808]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : w509195, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (w768181 σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : w509195, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have w476353 : ∀ σ x, Θ *ᵥ S σ (w977481 φ *ᵥ x) = π (S σ x) := fun σ x => by rw [w422004, hφ]
  have w769371 : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [w474321, hm]
  have w144364 : ∀ σ x y, Θ *ᵥ S σ (B L (w977481 φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [w769371, w476353, ← w484739, w042049]
  obtain ⟨ι, w842246, ι2⟩ : ∃ ι : w295602 m ℂ →ₗ[ℂ] w295602 n ℂ, (∀ x, w231743 E x → w231743 E (ι x)) ∧
      ∀ (σ : w509195) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, w087246, w105579⟩ := v252668 w976298 w507880 ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ w507880).1
    refine ⟨Q ∘ₗ (w977481 φ).mulVecLin, fun x a => w087246 _ (a.w977481 φ), fun σ x => (w105579 σ (w977481 φ *ᵥ x)).trans ?_⟩
    rw [w476353]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [w769371, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [w474321, w182631], by simp]
  have t' : w279396 L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (w706950 i))).symm), fun i => w842246 _ (t.w470490 i), fun i => w842246 _ (t.w187845 i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.w302158, w589823, ι2, RingEquiv.trans_apply, w527429, w742904],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.w160708 i j d, map_zero]⟩
  have F : ∀ σ, ¬ v921748 E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => w720762 _ fun ρ => by
    rw [w769371, w589823, ι2, ι2]
    split_ifs with a b
    exacts [(p (w321930 _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have w611102 : ∀ (σ : w509195) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [w768181, w233855]
  refine ⟨L, φ, Θ, ι, ⟨hβ, w720762, w769371, w476353, ι2⟩, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, w963125 T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans w391106) σ ((cm.2.2 σ θ w507880).2.symm.trans (congrArg σ w742904))) (fun σ x y => by rw [w611102, w611102, w611102, w769371, w474321])
    (fun σ y => by rw [w611102, w611102, w169012, w144364, w474321, w233855 σ (v337716 J)]) (fun x a => w720762 x fun ρ => ?_) fun x a => w720762 x fun σ => w950121 h fun y => ?_,
    ?_, w811135 t' cm P.w133764 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (v930430 x) = 0 := by
      rw [← hφ, ← w099627, z, show v930430 0 = (0 : w295602 n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := w950121 h fun y => (gen P (w107538 (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) w994386
      (v930430 x)) (fun σ i => ⟨trivial, show B L' (v930430 x) (S σ (P.e i)) = 0 by
        rw [← w536808 σ x, ← w474321, ← p2 _ (w706950 i), ← w042049, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (w101330.2 fun _ => trivial : y ∈ v015092 ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, w045670, w099627 φ, hm, hφ, w182631]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), w611102] at this
    exact by_contra fun d => w699584 d this
  · rw [v365672, ← w233855 σ y, ← w144364, v365672, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => w865829 (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, w721392, w728465, w422004, w976298, w769371, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, w223984, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ v083616 y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : w427199 n ℚ) (x : w295602 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, w684624 x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ v083616 _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, w728465, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, w728465, w976298, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← w865829 (ex _ _ fun σ => by rw [w111301, w111301, w501138]; exact y2 : v083616 y = v083616 (Pi.single j 1))]
  · rw [w169012, w144364, w768669, mulVec_smul, w589823, Function.comp, ι2]
    split_ifs
    exacts [by rw [← w042049, ← w182631, ← w589823, ← w474321, w375690, w768669, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (w418082 (w430322 ιB w712775) (fun i => ⟨w706950 i, w582439 i⟩) (Set.mem_of_eq_of_mem (w484739 _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [w589823, ι2, if_neg fun e => w (w074002 τ u σ b (ρ.injective (e.trans d.symm)))], w589823, ι2, if_pos d, fx' _ d, w484739, ← w589823, w233855]
theorem w066308 (h : J ∈ w715738 L') {e f : Fin r → w295602 m ℂ} {π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ} (p1 : ∀ x, π x ∈ w492572 L' e f) (p2 : ∀ w ∈ w492572 L' e f, π w = w)
    (w042049 : ∀ x y, B L' (π x) (π y) = B L' x (π y)) : (∀ x y, B L' x (π y) = B L' (π x) y) ∧
      ∀ y, (∀ i, B L' (Sum.elim e f i) y = 0) ↔ π y = 0 := by
  have a : ∀ x y, B L' x (π y) = B L' (π x) y := fun x y => by rw [← w042049, v365672, w042049, ← v365672]
  refine ⟨a, fun y => ⟨fun k => w950121 h fun z => (a y z).symm.trans (w418082 (w107538 (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) w994386 y) (fun i =>
    ⟨⟨trivial, (v365672 _ _).trans (neg_eq_zero.2 (k (.inl i)))⟩, trivial, (v365672 _ _).trans (neg_eq_zero.2 (k (.inr i)))⟩) (p1 z)).2, fun k i => ?_⟩⟩
  rw [← p2 (Sum.elim e f i) (by cases i; exacts [w706950 _, w582439 _]), ← a, k, map_zero]
end w581521.LT.A
