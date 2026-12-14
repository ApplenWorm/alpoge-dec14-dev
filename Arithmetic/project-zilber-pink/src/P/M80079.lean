import P.M50717
import P.M49578

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
variable {n m r : ℕ} {L : w148367 n} {L' : w148367 m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : w295602 m ℝ}

theorem w950121 (h : J ∈ w715738 L') {x : w295602 m ℂ} (z : ∀ y, B L' x y = 0) : x = 0 :=
  w128633 h (ext_iff_mulVec.2 fun y => (z y).trans (zero_mulVec y).symm)
theorem w314679 (h : J ∈ w715738 L') (P : w290982 L' J E' A ⊤) (t : w279396 L' E A P.e P.f P.c) (cm : w296332 E) : ∃ π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ,
    (∀ x, π x ∈ w492572 L' P.e P.f) ∧ (∀ w ∈ w492572 L' P.e P.f, π w = w) ∧ (∀ x y, B L' (π x) (π y) = B L' x (π y)) ∧
      (∀ x y, π (B L' x y) = B L' (π x) (π y)) ∧ ∀ σ, v921748 E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x) := by
  have i : ∀ x, ∀ w ∈ w492572 L' P.e P.f, B L' x w ∈ w492572 L' P.e P.f := fun x w => w001567 P (w101330.2 fun _ => trivial)
  choose u u1 w780697 using fun j => v989340 h (fun _ => t.w347130) (i _) w712775 (i (Pi.single j 1))
  obtain ⟨π, p1, p2⟩ : ∃ π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ, (∀ x, π x ∈ w492572 L' P.e P.f) ∧ ∀ x, ∀ w ∈ w492572 L' P.e P.f, B L' (π x) w = B L' x w :=
    ⟨Fintype.linearCombination ℂ u, fun x => show ∑ j, x j • u j ∈ _ from sum_mem fun j _ => Submodule.smul_mem _ _ (u1 j), fun x w a => LinearMap.congr_fun
      (f := (B L').flip w ∘ₗ Fintype.linearCombination ℂ u) (g := (B L').flip w) ((Pi.basisFun ℂ _).ext fun j => by
        have := w780697 j w a
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this.symm) x⟩
  have ch : ∀ x, ∀ v ∈ w492572 L' P.e P.f, (∀ w ∈ w492572 L' P.e P.f, B L' v w = B L' x w) → π x = v := fun x v a b =>
    sub_eq_zero.1 (w950121 h fun y => by
      rw [v365672, ← p2 y _ (sub_mem (p1 x) a), v365672, map_sub, LinearMap.sub_apply, p2 x _ (p1 y), b _ (p1 y), sub_self, neg_neg])
  refine ⟨π, p1, fun w a => ch w w a fun _ _ => rfl, fun x y => p2 x _ (p1 y), fun x y => ch _ _ (i _ _ (p1 y)) fun w a => ?_,
    fun σ p x => ch _ _ (t.w670427 cm p (p1 x)) fun w a => ?_⟩
  · rw [eq_sub_of_add_eq (w707046 x y w).symm, eq_sub_of_add_eq (w707046 (π x) (π y) w).symm, p2 x w a, p2 y w a, p2 x _ (i y w a),
      p2 y _ (i x w a)]
  · rw [← w233855 σ w, ← w474321, ← w474321, p2 _ _ (t.w670427 cm (fun u v w => σ.symm_apply_eq.2 (p u v w).symm) a)]

theorem v252668 {Θ : Matrix (Fin m) (Fin n) ℂ} {Ω : w427199 n ℤ} {θ : ℂ} (h : ∀ x, Θ *ᵥ w977481 Ω *ᵥ x = θ • Θ *ᵥ x) (w507880 : θ ∈ E)
    (s : Finset ℂ) (a : ∀ z ∈ s, z ∈ E) : ∃ Q : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ, (∀ v, w231743 E v → w231743 E (Q v)) ∧
      ∀ (σ : w509195) v, Θ *ᵥ S σ (Q v) = (∏ z ∈ s, (θ - σ z) / (σ θ - σ z)) • Θ *ᵥ S σ v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.id, fun _ => id, by simp⟩
  | insert z s d ih =>
    obtain ⟨Q, w087246, w105579⟩ := ih fun y b => a y (Finset.mem_insert_of_mem b)
    have b := a z (Finset.mem_insert_self _ _)
    refine ⟨(θ - z)⁻¹ • ((w977481 Ω).mulVecLin ∘ₗ Q + -z • Q), fun v c => (((w087246 v c).w977481 Ω).add ((w087246 v c).smul (neg_mem b))).smul
      (inv_mem (sub_mem w507880 b)), fun σ v => ?_⟩
    change Θ *ᵥ S σ ((θ - z)⁻¹ • (w977481 Ω *ᵥ Q v + -z • Q v)) = _
    rw [w768669, map_add, w768669, w422004, mulVec_smul, mulVec_add, mulVec_smul, h, w105579, Finset.prod_insert d, map_inv₀, map_sub, map_neg,
      div_eq_mul_inv (θ - σ z)]
    module

theorem w874811 (π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ) {θ : ℂ} (i : IsIntegral ℤ θ) {Λ : Submodule ℤ (w295602 m ℂ)}
    (le : ∀ N : AddSubgroup (w295602 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (v930430 x) ∈ N) → ∀ v ∈ Λ, v ∈ N) : Λ.FG := by
  obtain ⟨F, w459039, w367924⟩ : ∃ F : Fin m → Submodule ℤ (w295602 m ℂ), (∀ j, (F j).FG) ∧ ∀ j, ∀ a ∈ Algebra.adjoin ℤ {θ},
      a • π (Pi.single j 1) ∈ F j := ⟨_, fun j => i.fg_adjoin_singleton.map
    ((LinearMap.toSpanSingleton ℂ _ (π (Pi.single j 1))).restrictScalars ℤ), fun j a u => ⟨a, u, rfl⟩⟩
  refine isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (Submodule.fg_iSup F w459039)) Λ fun v u =>
    (le (iSup F).toAddSubgroup (fun k x => ?_) v u :)
  rw [pi_eq_sum_univ' (v930430 x), map_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_smul]
  exact Submodule.mem_iSup_of_mem j (w367924 j _ (mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) k) (intCast_mem _ (x j))))
theorem w641148 {π : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) :
    ∃ (n : ℕ) (L : w148367 n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : w427199 n ℤ),
      (Function.Injective fun x => Θ *ᵥ v930430 x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ w977481 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ w977481 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (w295602 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (v930430 x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  obtain ⟨Λ, le, g⟩ : ∃ Λ : Submodule ℤ (w295602 m ℂ), (∀ N : AddSubgroup (w295602 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (v930430 x) ∈ N) →
      ∀ v ∈ Λ, v ∈ N) ∧ ∀ (k : ℕ) x, θ ^ k • π (v930430 x) ∈ Λ := by
    refine ⟨.span ℤ (Set.range fun q : ℕ × w295602 m ℤ => θ ^ q.1 • π (v930430 q.2)), fun N a v u => ?_,
      fun k x => Submodule.subset_span ⟨(k, x), rfl⟩⟩
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨q, rfl⟩ := b; exact a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have cl : ∀ ψ : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (v930430 x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have fg := w874811 π i le
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (v930430 x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← w045670]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨n, L, Θ, a, b, c⟩ := w502884 (L' := L') fg fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (w856003 j)⟩
  obtain ⟨φ, hφ⟩ := v152324 π fun j => (b _).1 (by simpa only [pow_zero, one_smul, w856003] using g 0 (Pi.single j 1))
  obtain ⟨Ω, w976298⟩ := v152324 (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨n, L, Θ, φ, Ω, a, c, hφ, w976298, fun N e j => le N e _ (d j)⟩

theorem w307637 (a2 : w810138.F.w410957) : Top.w934732 := fun m L' J h E' r A P E _ cm le => by
  classical
  have t : w279396 L' E A P.e P.f P.c := { w881442 P with w470490 := fun i k => le ((w881442 P).w470490 i k), w187845 := fun i k => le ((w881442 P).w187845 i k) }
  obtain ⟨π, p1, p2, w042049, w182631, w682313⟩ := w314679 h P t cm
  obtain ⟨θ, w507880, w010263, w742904, w321930, T, T1, w074002⟩ := w031609 cm
  obtain ⟨n, L, Θ, φ, Ω, inj, hm, hφ, w976298, ind⟩ := w641148 w182631 w010263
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
  refine ⟨n, L, φ, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, w963125 T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans w391106) σ ((cm.2.2 σ θ w507880).2.symm.trans (congrArg σ w742904))) (fun σ x y => by rw [w611102, w611102, w611102, w769371, w474321])
    (fun σ y => by rw [w611102, w611102, w169012, w144364, w474321, w233855 σ (v337716 J)]) (fun x a => w720762 x fun ρ => ?_) fun x a => w720762 x fun σ => w950121 h fun y => ?_,
    ?_, t'.mk' cm P.w133764 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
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

end w581521.LT.A
