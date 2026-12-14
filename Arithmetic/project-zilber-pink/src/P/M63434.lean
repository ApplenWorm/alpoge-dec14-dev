import P.M17415
import P.M11423

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Complex w581521.Lie w581521.L w581521.Top w581521.Top.U
open scoped ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : w559729} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Finset (Fin r → ℤ)} {ϖ : Fin r → ℤ}

theorem w074208 (d : A.det ≠ 0) (w236842 : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) : s.card ≤ 3 ^ r :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1) (fun m => ϖ - m ᵥ* A)
    (fun m a => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (w236842 m a i)))) fun a _ b _ e =>
      sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).trans_eq (by simp)
theorem w779395 (a : ∀ m, m ∈ s ↔ w038703 A ϖ m) (w236842 : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) (o : 0 ∈ s) {c : Fin r → ℂ} (c0 : ∀ i, c i ≠ 0)
    (y : s → ℂ) : (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * c i = y m) ↔
      y = fun m => ∏ i, (c i)⁻¹ ^ m.1 i := by
  have k : ∀ (m : Fin r → ℤ) j, (∏ i, (c i)⁻¹ ^ (m + Pi.single j 1 : Fin r → ℤ) i) * c j = ∏ i, (c i)⁻¹ ^ m i := fun m j => by
    simp only [Pi.add_apply, zpow_add₀ (inv_ne_zero (c0 _)), Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single (f := fun i => (c i)⁻¹ ^ (Pi.single j 1 : Fin r → ℤ) i) j
      (fun i _ d => by rw [Pi.single_eq_of_ne d, zpow_zero]) (by simp), Pi.single_eq_same, zpow_one, inv_mul_cancel_right₀ (c0 j)]
  refine ⟨fun ⟨u, v⟩ => funext fun ⟨m, b⟩ => ?_, by rintro rfl; exact ⟨by simp, fun m m' i e => by simp only [e, k]⟩⟩
  have w := (a m).1 b
  induction w with
  | z => exact u.trans (by simp)
  | s m i w ih =>
    have q := (a m).2 w
    have t := abs_le.1 (w236842 m q i)
    generalize (ϖ - m ᵥ* A) i = x at b t
    obtain rfl | rfl | rfl : x = 1 ∨ x = 0 ∨ x = -1 := by omega
    · exact mul_right_cancel₀ (c0 i) ((v ⟨m, q⟩ ⟨_, b⟩ i rfl).trans ((ih q).trans (k m i).symm))
    · simpa only [Pi.single_zero, add_zero] using ih q
    · have e : m = m + Pi.single i (-1) + Pi.single i 1 := by rw [Pi.single_neg, neg_add_cancel_right]
      exact (v ⟨_, b⟩ ⟨m, q⟩ i e).symm.trans ((congrArg (· * c i) ((ih q).trans
        (congrArg (fun m : Fin r → ℤ => ∏ i, (c i)⁻¹ ^ m i) e))).trans (k _ i))
theorem w356247 (P : w290982 L J E A ⊤) (w513829 : J ∈ w715738 L) (cm : w296332 E) (w085426 : Ab A (Set.range P.μ)) :
    ∃ (s : Finset (Fin r → ℤ)) (o : 0 ∈ s), s.card ≤ 3 ^ r ∧ ∃ Q : v208099 L J E s,
      (∀ i, Q.ρ (P.e i) = w842049 s i ∧ Q.ρ (P.f i) = (w842049 s i)ᵀ) ∧
      (∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → Q.ρ x = 0) ∧ ∀ y : s → ℂ,
        (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * -P.c i = y m) ↔ y = Q.h := by
  have : LieAlgebra.IsKilling ℂ (G L) := w881889 L ℂ w513829
  obtain ⟨ϖ, ⟨w579066, w⟩, w731930⟩ := w085426
  have d := w771953 P.w133764.1
  have t := P.w133764.1.two
  obtain ⟨s, a, w785338, w236842⟩ := w679632 d w
  have r' := w280824 t P.w133764.1.neg w785338 w236842
  have top := w369169.top P w513829 cm
  obtain ⟨sf, w072722⟩ : _ ∧ v667774 (L := G L) A P.e P.f := w369169.w072722 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := w072722.v416055 d t ne r' w094302 top
  have o := (a 0).2 .z
  have ne' : ∀ i, w842049 s i ≠ 0 := fun i => (P.w133764.1.con {i | w842049 s i ≠ 0} ((Function.ne_iff.1 w579066).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (w913999 t w785338 w236842 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have w597002 : ∀ i p q, w842049 s i p q ∈ E := fun i p q => by rw [w842049, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, o, w074208 d w236842, ⟨ρ, _, lie, w112052 (L := G L) top lie val z, w348291 ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (w597002 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (w597002 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (w369169.w879939 P cm i))) _, ?_⟩, w313531 (w628957 L) w457624 w533836 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => w128633 w513829 (ext_of_mulVec_single fun l => (w369169.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, val, z,
    w779395 a w236842 o fun i => neg_ne_zero.2 (sf i).1⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [w059037, v511422, u, v, w611040, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : w295602 n ℂ) := congrArg (fun w : w295602 n ℂ => σ ∘ w)
      (v569334 (L := G L) top lie val w072722 r' d t ne ne' (b σ.symm) i).1
    rwa [w059512, w445960, v356608] at this
  obtain ⟨q, hq⟩ := v930599 (L := G L) (x := σ.symm ∘ v337716 J) lie val z w072722 d (w913999 t w785338 w236842) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(w223442 (P.w375690 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (w223442 (w369169.v229546 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := w552020 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (w731930 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (w369169.v458770 P w513829 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((w369169.w072722 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, v431237, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem w256488 (P : w290982 L J E A ⊤) (w513829 : J ∈ w715738 L) (cm : w296332 E) {ρ ρ' : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (l : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (l' : ∀ x y, ρ' (ad L ℂ x *ᵥ y) = ρ' x * ρ' y - ρ' y * ρ' x)
    (v : ∀ i, ρ (P.e i) = ρ' (P.e i) ∧ ρ (P.f i) = ρ' (P.f i))
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → ρ x = ρ' x) (x) : ρ x = ρ' x :=
  have k : ∀ y x, ρ y = ρ' y → ρ x = ρ' x → ρ (ad L ℂ y *ᵥ x) = ρ' (ad L ℂ y *ᵥ x) := fun y x a b => by rw [l, l', a, b]
  all (L := G L) (w369169.top P w513829 cm) (LinearMap.eqLocus ρ ρ') z v (fun i x a => ⟨k _ x (v i).1 a, k _ x (v i).2 a⟩) x
theorem v208099.w913679 (R : v208099 L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ Q : v208099 L J E τ, (Q.h = fun j => R.h (o j).1) ∧
      ∀ x, Q.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o := by
  obtain ⟨Φ, u, a, b, c⟩ := w502347 (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.w536605 k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, rfl, fun x => u _⟩
  · have := congrArg Φ (R.w313531 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.w375690 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩
theorem w133160 {V : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V) (a : ∀ x y, B x y = -B y x)
    (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) (b₀ : Module.Basis (Fin n) ℚ V) {d : ℚ} (d0 : d ≠ 0)
    (c : Fin n × Fin n × Fin n → ℤ) (hc : ∀ p, (c p : ℚ) = d * b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1) :
    ∃ (L : w148367 n) (e : V ≃ₗ[ℚ] w295602 n ℚ), (∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y) ∧ (∀ i k j, L.c i k j = c (i, k, j)) ∧
      ∀ k, e.symm (Pi.single k 1) = d • b₀ k := by
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] w427199 n ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have w573381 : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => hc (i, k, j)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_, fun _ _ _ => rfl, fun k => by rw [← hb]; simp [Pi.single_apply]⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w573381, w573381, w573381, w573381, w573381, ← map_sub, j]
  · rw [← w573381, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]
open w581521.LT.M.v208099
theorem v208099.w879491 {D : w063846} (R : v208099 D.L D.y₀ E (Fin (r + 1))) (cm : w296332 E) (w575353 : 0 < r) (z : D.y₀ ≠ 0) (e : M.w592866 E R.h ≃ₗ[ℚ] w295602 n ℚ)
    (he : ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) : ∃ (α : Matrix (Fin n) (Fin D.n) ℚ) (pt : w343542 α *ᵥ D.y₀ ∈ w715738 L),
      w925012 D ⟨n, L, _, pt⟩ α 0 ∧ ∃ P : w290982 L (w343542 α *ᵥ D.y₀) E (CartanMatrix.A r) ⊤, (P.v359527 ∧ ∃ σ, P.μ σ ≠ 0) ∧
        ∃ R' : v208099 L (w343542 α *ᵥ D.y₀) E (Fin (r + 1)), R'.h = R.h ∧ R'.ρ = w980156 e ∧ (∀ x, R'.ρ (w246276 ℂ α *ᵥ x) = R.ρ x) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.w662836 := by
  have := cm.1
  obtain ⟨K⟩ := w596096 E
  have v1 : ∀ {n} (k : Fin n), w972854 ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [w972854, Pi.single_apply, apply_ite]
  let g : w295602 D.n ℚ →ₗ[ℚ] M.w592866 E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.w592866 E R.h).toSubmodule fun x => show R.ρ (w972854 ℂ x) ∈ M.w592866 E R.h from ⟨fun p q => by
      rw [w208015, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.w536605 k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.w313531 (w972854 ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (w972854 ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have w168457 : w949582 D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← w172034, ← w824640, R.lie, Ring.lie_def]
  have k : ∀ x, w980156 e (w246276 ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [w208015 R.ρ]
    refine (w208015 (w980156 e ∘ₗ (w246276 ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, w172034, a]
    exact (w162223 e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : v337716 (w343542 α *ᵥ D.y₀) = w246276 ℂ α *ᵥ v337716 D.y₀ := (w801708 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : v208099 L (w343542 α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨w980156 e, R.h, w357368 _ fun i j => by
      have := w162223 e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, w474876, Rat.cast_intCast])),
    fun x => (w161236 e x).1, fun l p q => by
      rw [w980156, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (w161236 e x).2,
    w988363 e K, fun σ => by rw [j, v458770, k]; exact R.w375690 σ⟩
  have s := fun M => w325723 e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.v750528 (M := M)
  have w020667 : ∀ p q, p ≠ q → ∃ x : w295602 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.w662836 := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.v749107 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (v337716 x) fun σ => w443571 (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := w020667 p q d
    rw [← b, ← R'.lie, ← w445960 σ w, ← w059512, w108612, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, v356608, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.w524655 cm w575353 w020667 fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.w630281 ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨α, pt, w894284 w764984 w168457 i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), P,
    ⟨hP.1, w653426 P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (v337716 D.y₀) fun σ => ?_) l))⟩, R', rfl, rfl, k, hP.2⟩
  rw [← k, ← v458770, ← j, u, show v337716 (0 : w295602 n ℝ) = 0 from funext fun _ => ofReal_zero, v356608, map_zero]

end w581521.LT.M
