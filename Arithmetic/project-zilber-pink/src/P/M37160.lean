import P.M32320
import P.M25933
import P.M22447

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.X
open Matrix LieAlgebra LieModule w581521.Lie w581521.LT Finset
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H 𝔲 : LieSubalgebra ℂ 𝔤} {r : ℕ}
  {b : Basis (Fin r) H} [IsKilling ℂ 𝔲] {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜 : Set 𝔲} {μ y : 𝔲}

theorem w128877 {M : Matrix (Fin r) (Fin r) ℤ} (h : 4 ≤ r) (k : Is M (CartanMatrix.D r)) : ∃ y p, M *ᵥ y = (2 : ℤ) • p ∧ y ⬝ᵥ p = 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨e, k⟩ := k
  obtain rfl : M = (CartanMatrix.D (r + 4)).submatrix e e := (reindex e e).eq_symm_apply.2 k
  refine ⟨(Pi.single (Fin.natAdd r 2) 1 - Pi.single (Fin.natAdd r 3) 1) ∘ e, (Pi.single (Fin.natAdd r 2) 1 -
    Pi.single (Fin.natAdd r 3) 1) ∘ e, (submatrix_mulVec_equiv _ _ e e).trans (funext fun i => ?_),
    (comp_equiv_dotProduct_comp_equiv _ _ e).trans (by simp)⟩
  simp only [Function.comp_assoc, e.self_comp_symm, Function.comp_id, Function.comp_apply, mulVec_sub, mulVec_single_one,
    Pi.sub_apply, col_apply, w577489 _ _ h, Pi.smul_apply, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd, smul_eq_mul,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  grind
theorem v343061 (R : v035323 H 𝔲) (m : y.1 ∈ H) (c : ∀ z : 𝔲, ⁅y, ⁅y, ⁅y, z⁆⁆⁆ = ⁅y, z⁆) : ∃ (δ : ℤ) (p : Fin r → ℤ), δ ≠ 0 ∧ w550987 b (δ • ⟨y, m⟩) p := by
  classical
  obtain ⟨I, _, B, w, W⟩ := w117333 b
  have := b.isLieAbelian_cartan
  have w085426 : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  let T := H.comap 𝔲.incl
  have : IsLieAbelian T := ⟨fun x y => Subtype.ext (Subtype.ext (w085426 _ x.2 _ y.2))⟩
  have : T.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun (y : 𝔲) k => R.2.1 y y.2 fun t l => (lie_skew _ _).symm.trans
    (neg_eq_zero.2 (B.forall_coord_eq_zero_iff.1 fun j => by
      have := congrArg (B.repr · j) (w085426 t l.2 ⁅t, y.1⁆ ((T.mem_normalizer_iff' y).1 k ⟨t, l.1⟩ l.2))
      simpa [w106649 (W.w648953 ⟨t, l.2⟩)] using this))) T.le_normalizer⟩
  obtain ⟨ι, _, ⟨b'⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι T) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem T).nonempty_base.some).nonempty⟩
  obtain ⟨J, _, B', w', W'⟩ := w117333 b'
  choose q _ e using fun i => w778835 (x := y) ((pow_three _).trans (LinearMap.ext c)) (b'.sl2 i).e_ne_zero
    (b'.baseSupp_apply_smul_e i ⟨y, m⟩).symm
  choose η k using fun i j => (M.w938564 (w583164 (f := 𝔲.incl) Subtype.val_injective (b'.sl2 i)) (b.sl2 j).e_ne_zero
    (b.baseSupp_apply_smul_e j ⟨_, (b'.h' i).2⟩).symm).1
  have := congrArg (fun t : T => t.1.1) (sub_eq_zero.1 (W'.v584265 (x := b'.A.det • ⟨y, m⟩ - ∑ j, (adjugate b'.A *ᵥ q) j • b'.h' j)
    fun i => by rw [map_sub, w383916, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, map_zsmul, e]; simp))
  refine ⟨_, (adjugate b'.A *ᵥ q) ᵥ* of η, b'.nondegen.det_ne_zero, fun j => ?_⟩
  rw [show b'.A.det • (⟨y, m⟩ : H) = ∑ i, (adjugate b'.A *ᵥ q) i • ⟨_, (b'.h' i).2⟩ from Subtype.ext (by simpa using this)]
  simp only [map_sum, map_zsmul, k]
  simp [vecMul, dotProduct]
omit [IsSimple ℂ 𝔤] in
theorem sig {ν : 𝔤} (h : v062926 ν = ⊤) : ∃ σ : 𝔤 →ₗ⁅ℂ⁆ 𝔤, (∀ y, σ (σ y) = y) ∧ ∀ y, σ y = y ↔ y ∈ v062926 ((2 : ℂ)⁻¹ • ν) := by
  have l := fun c => Module.End.eigenspace_le_maxGenEigenspace (f := toEnd ℂ 𝔤 𝔤 ν) (μ := c)
  obtain ⟨σ, s, t⟩ := w236211 (a := ν) (.id ℂ) fun c y m n => by_contra fun q => n (((toEnd ℂ 𝔤 𝔤 ν).independent_maxGenEigenspace
    c).le_bot ⟨m, h.ge.trans (iSup_le fun k : ℤ => le_iSup₂_of_le (k : ℂ) (fun e => q ⟨k, e.symm⟩) (l k)) trivial⟩)
  have e : ∀ (k : ℤ) y, y ∈ (LieAlgebra.ad ℂ 𝔤 ((2 : ℂ)⁻¹ • ν)).eigenspace k ↔ y ∈ (toEnd ℂ 𝔤 𝔤 ν).eigenspace (2 * k : ℤ) := fun k y => by
    simp [inv_smul_eq_iff₀, smul_smul]
  refine ⟨σ, s, fun y => ⟨fun k => ?_, fun k => (iSup_le fun k y m => ?_ : v062926 _ ≤ σ.toLinearMap.eqLocus .id) k⟩⟩
  · have := h.ge.trans (iSup_le fun k y m => ?_ : v062926 ν ≤ (v062926 ((2 : ℂ)⁻¹ • ν)).comap (σ.toLinearMap + .id)) (Submodule.mem_top (x := y))
    · exact (Submodule.smul_mem_iff _ (two_ne_zero' ℂ)).1 (by simpa [k, two_smul] using this)
    change σ y + y ∈ v062926 _
    rw [t _ k rfl y (l _ m)]
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
    · exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j ((e j y).2 m))) (Submodule.mem_iSup_of_mem j ((e j y).2 m))
    · simp [zpow_add₀, _root_.zpow_mul]
  · exact (t _ _ rfl y (l _ ((e k y).1 m))).trans (by simp [_root_.zpow_mul])
theorem w766262 (w457948 : v824674) (w480433 : w861002) {N} (h : w331343 b.A N) {d : ℂ} (d0 : d ≠ 0) (w451517 : ∀ x x' p q, w550987 b x p → w550987 b x' q →
    killingForm ℂ 𝔤 x x' = N p q * d) (R : v035323 H 𝔲) (D : w007618 𝔥 𝓜) (t : ∀ ν ∈ 𝓜, ∃ x : H, ∃ q, x.1 = ν ∧ w550987 b x q ∧ w301072 b.A q)
    (m : μ ∈ 𝓜) (c : ∀ z : 𝔲, ⁅μ, ⁅μ, ⁅μ, z⁆⁆⁆ = ⁅μ, z⁆) (I : LieIdeal ℂ 𝔲) (a : y ∈ I) (a' : μ - y ∈ Iᶜ) (w253539 : y ≠ 0) :
    ∃ n : ℚ, killingForm ℂ 𝔤 μ y = n * d ∧ 1 / 2 ≤ n ∧ (n ≤ 1 → ∀ z ∈ LieSubmodule.lieSpan ℂ 𝔲 {y}, ∃ h ∈ 𝔥, h - z ∈ Iᶜ) := by
  have := w129671 (I := I)
  obtain ⟨π, p1, p2⟩ := w314679 I
  have D' := (w480433 𝔲 𝔥 𝓜 D).2.2 I π p2
  obtain ⟨_, r', -⟩ := w480433 I _ _ D'
  obtain rfl : y = π μ := sub_eq_zero.1 (w732350 (sub_mem a (π μ).2) (by simpa using sub_mem (p1 μ) a'))
  have ac : ∀ (x : 𝔲) (z : I), ⁅x, z.1⁆ = ⁅(π x).1, z.1⁆ := fun x z => sub_eq_zero.1 ((sub_lie _ _ _).symm.trans
    ((lie_skew _ _).symm.trans (neg_eq_zero.2 (v888293 z.2 (p1 x)))))
  have pp : ∀ x z : 𝔲, ⁅(π x).1, z⁆ = π ⁅x, z⁆ := fun x z => by rw [← lie_skew, ac, lie_skew, π.map_lie]; rfl
  have w042049 : ∀ x, π (π x) = π x := fun x => Subtype.ext (sub_eq_zero.1 (w732350 (sub_mem (π x).2 (π _).2) (p1 _))).symm
  have c' : ∀ z : 𝔲, ⁅(π μ).1, ⁅(π μ).1, ⁅(π μ).1, z⁆⁆⁆ = ⁅(π μ).1, z⁆ := fun z => by
    rw [pp μ z, pp, pp, π.map_lie, w042049, π.map_lie μ, w042049, ← π.map_lie, ← π.map_lie, c]
  obtain ⟨x, p, e, v, mp⟩ := t μ m
  have := b.isLieAbelian_cartan
  have w096572 : (π μ).1.1 ∈ H := R.2.1 _ (π μ).1.2 fun s l => by
    have := pp μ ⟨s, l.1⟩
    rw [show ⁅μ, (⟨s, l.1⟩ : 𝔲)⁆ = 0 from Subtype.ext ((congrArg (⁅·, s⁆) e).symm.trans
      (congrArg Subtype.val (trivial_lie_zero H H x ⟨s, l.2⟩))), map_zero] at this
    exact congrArg Subtype.val this
  obtain ⟨δ, p', δ0, v'⟩ := v343061 (b := b) R w096572 c'
  obtain ⟨J, _, B, w, W⟩ := w117333 b
  have p0 : p ≠ 0 := fun z => w253539 (by
    rw [show μ = 0 from Subtype.ext (e.symm.trans (congrArg Subtype.val (W.v584265 fun i => by simp [v i, z]))), map_zero]; rfl)
  have hn : killingForm ℂ 𝔤 x (π μ).1.1 = (N p p' / δ : ℚ) * d := mul_left_cancel₀ (Int.cast_ne_zero.2 δ0) (by
    rw [← zsmul_eq_mul, ← map_zsmul, ← mul_assoc, Rat.cast_div, Rat.cast_intCast, mul_div_cancel₀ _ (Int.cast_ne_zero.2 δ0)]
    exact w451517 _ _ _ _ v v')
  generalize N p p' / δ = n at hn
  have s : ∀ z : I, ⁅π μ, z⁆ = z ∨ ⁅π μ, z⁆ = -z → (z ≠ 0 → 1 / 2 ≤ n) ∧ (n ≤ 1 → z ∈ 𝔥.map π) := fun z k => by
    obtain ⟨ε, l, k⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ⁅ε • π μ, z⁆ = -z :=
      k.elim (fun k => ⟨-1, .inr rfl, by rw [neg_one_zsmul, neg_lie, k]⟩) fun k => ⟨1, .inl rfl, by rwa [one_zsmul]⟩
    have c'' : ∀ z : I, ⁅π μ, ⁅π μ, ⁅π μ, z⁆⁆⁆ = ⁅π μ, z⁆ := fun z => Subtype.ext (c' z)
    obtain ⟨V, K, _, _, _, _, _, B', w', o, g⟩ := w815106 b w457948 (p := ε • p) ⟨smul_ne_zero (by omega) p0, h.sym.symm ▸ fun u a => by
      rcases l with rfl | rfl <;> simpa using mp u a⟩
    exact w020667 g h d0 w451517 (μ := ε • x) (x := ε • ⟨_, w096572⟩) (p' := ε • p') (fun i => by simp [v i]) (f := 𝔲.incl.comp I.incl)
      (Subtype.val_injective.comp Subtype.val_injective) D' r' (Set.forall_mem_image.2 fun ν k => let ⟨x, q, u, s, t⟩ := t ν k
        ⟨x, q, s, t, fun y => u ▸ congrArg Subtype.val (ac ν y)⟩) (zsmul_mem (D'.mem ⟨μ, m, rfl⟩) ε)
      (fun z => by rcases l with rfl | rfl <;> simp only [one_zsmul, neg_one_zsmul, neg_lie, lie_neg, neg_neg, c''])
      rfl (fun z => by rw [AddSubgroupClass.coe_zsmul, zsmul_lie, zsmul_lie, map_zsmul, e]; exact congrArg (ε • ·.1) (ac μ z)) δ0
      (fun i => by rw [smul_comm, map_zsmul, v']; simp) (by rcases l with rfl | rfl <;> simp [hn]) k
  have s' : ∀ z : 𝔲, ⁅(π μ).1, z⁆ = z ∨ ⁅(π μ).1, z⁆ = -z → ⁅π μ, π z⁆ = π z ∨ ⁅π μ, π z⁆ = -π z := fun z k => by
    rw [← w042049 μ, ← π.map_lie, ← map_neg]; exact k.imp (congrArg π) (congrArg π)
  refine ⟨n, e ▸ hn, by_contra fun q => w253539 (congrArg Subtype.val ((w042049 μ).symm.trans (gen (𝔥 := (⊥ : LieSubalgebra ℂ I).comap π) c'
    (fun z k => by_contra fun o => q ((s _ (s' z k)).1 o)) _ (LieSubmodule.subset_lieSpan rfl)))), fun l z k =>
    (gen (𝔥 := (𝔥.map π).comap π) c' (fun z k => (s _ (s' z k)).2 l) z k).imp fun g o => ⟨o.1, ?_⟩⟩
  simpa [show π g = π z from o.2] using p1 (g - z)

theorem w920718 (w510753 : w672629) (w163234 : w280151) : w831905 := fun _ w480433 _ w939384 w457948 𝔤 _ _ _ _ H r b 𝔲 𝔥 𝓜 _ D R _ hM nb ih => by
  have w902116 : ∀ I : LieIdeal ℂ 𝔲, (∀ μ ∈ 𝓜, μ ∈ I) → I = ⊤ := fun I k => eq_top_iff.2 (D.gen.ge.trans (LieSubmodule.lieSpan_le.2 k))
  obtain z | ⟨μ₀, m₀, n₀⟩ : (∀ μ ∈ 𝓜, μ = 0) ∨ ∃ μ ∈ 𝓜, μ ≠ 0 := by grind
  · exact .inr fun a _ x m => by rw [show x = 0 from congrArg Subtype.val ((w902116 ⊥ z).ge (LieSubmodule.mem_top ⟨x, m⟩) :), zero_lie]
  obtain ⟨_, r', -⟩ := w480433 𝔲 𝔥 𝓜 D
  obtain ⟨J, _, B, w, W⟩ := w117333 b
  choose p p1 p2 using fun x : 𝓜 => w751243.min (b' := b) (f := LieHom.id) (z := ⟨x.1, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2
  have p0 : p ⟨μ₀, m₀⟩ ≠ 0 := fun e => n₀ (Subtype.ext (congrArg (fun t : H => t.1) (W.v584265 fun i =>
    (p1 ⟨μ₀, m₀⟩ i).trans (by simp [e]))))
  have c : ∀ μ ∈ 𝓜, ∀ z : 𝔲, ⁅μ, ⁅μ, ⁅μ, z⁆⁆⁆ = ⁅μ, z⁆ := fun μ m z => Subtype.ext
    (LinearMap.congr_fun ((pow_three _).symm.trans (hM μ m).2) z.1)
  by_cases w173738 : Ab b.A (Set.range p)
  · obtain ⟨ϖ, k, t⟩ := w173738
    obtain ⟨V, K, _, _, _, _, _, B', w', o, g⟩ := w815106 b w457948 k
    exact .inr fun a e x m => v234311 (f := 𝔲.incl) g k.1 D (fun ν l => ⟨_, _, rfl, p1 ⟨ν, l⟩, t _ ⟨_, rfl⟩⟩) e ⟨x, m⟩
  have ty' := (w939384 _ _ _ (w322225 b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left w173738
  have T := v685860 ty'
  obtain ⟨N, h⟩ := w399549 (w322225 b) T.1
  obtain ⟨d, d0, w451517⟩ := w331461 h (T.2.1.choose 0)
  have s := fun μ m y => w766262 (y := y) w457948 w480433 h d0 w451517 R D (fun ν l => ⟨_, _, rfl, p1 ⟨ν, l⟩, p2 _⟩) m (c μ m)
  have no : ¬ ∃ y ϖ, b.A *ᵥ y = (2 : ℤ) • ϖ ∧ y ⬝ᵥ ϖ = 2 := fun ⟨y, ϖ, e, e'⟩ => by
    have u := h.w022064 y ϖ
    rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
    replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
    refine w173738 ⟨ϖ, ⟨fun z => by simp [z] at u, T.1.symm ▸ h.w540829 (u.trans_lt one_lt_two)⟩, Set.forall_mem_range.2 fun x =>
      by_contra fun t => ?_⟩
    have k := w451517 _ _ _ _ (p1 x) (p1 x)
    rw [h.w040448 u (p2 x) t] at k
    have x0 : x.1 ≠ 0 := fun z => d0 (by simpa [z] using k.symm)
    obtain ⟨n, n1, -, w570428⟩ := s x x.2 x ⊤ trivial (by simp) x0
    exact x0 ((nb _ fun z l => (w570428 (Rat.cast_injective (mul_right_cancel₀ d0 (n1.symm.trans k))).le z l).elim fun g o =>
      sub_eq_zero.1 (w732350 (I := ⊤) trivial o.2) ▸ o.1).le (LieSubmodule.subset_lieSpan rfl))
  have E := (or_assoc.2 ty').resolve_right fun k => no (w128877 k.1 k.2)
  obtain ⟨I, ia, -⟩ := (eq_bot_or_exists_atom_le (⊤ : LieIdeal ℂ 𝔲)).resolve_left fun e => n₀ (e.le trivial)
  by_cases it : I = ⊤
  · have w942729 : IsSimple ℂ 𝔲 := ⟨fun K => it ▸ ia.le_iff.1 (le_top.trans it.ge), fun k => n₀ (w684624 (k.1 _))⟩
    have nd : ∃ μ ∈ v259673 b 𝔲, μ ≠ 0 := ⟨_, ⟨p2 _, μ₀, ⟨μ₀.2, (hM _ m₀).1⟩, fun i => (b.baseSupp_apply_smul_e i
      ⟨_, (hM _ m₀).1⟩).symm.trans (by rw [p1 ⟨μ₀, m₀⟩, Int.cast_smul_eq_zsmul])⟩, p0⟩
    refine (em' (H ≤ 𝔲.normalizer)).imp (LT.R.w407835 𝔤 H r b 𝔲 E R w942729 nd) fun k a e x m => ?_
    obtain k | ⟨ν, -, k, l⟩ := w510753 𝔤 H r b 𝔲 E R w942729 nd k
    · have := k (⨅ x ∈ 𝔥, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 x.1)) (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 x))
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, ad_apply, SetLike.le_def] at this
      exact this (fun z u a v y l => by rw [leibniz_lie, u _ y.2, v y l]; simp) (fun a u z v n s t => ih z v n s a t u x m) e
    obtain ⟨σ, s0, s1⟩ := sig k
    simp only [l] at s1
    exact sym (f := 𝔲.incl) Subtype.val_injective D r' s0 (fun u => (s1 _).2 (Submodule.mem_sup_left u.2)) (fun y k =>
      let ⟨u, a, z, c, e⟩ := Submodule.mem_sup.1 ((s1 y).1 k); ⟨⟨u, a⟩, fun t => by
        rw [← lie_skew, ← e]; exact neg_eq_zero.2 ((congrArg _ (add_sub_cancel_left u z)).trans (c t))⟩) (D.mem m₀) n₀ e ⟨x, m⟩
  exfalso
  obtain ⟨μ, m, u, v⟩ : ∃ μ ∈ 𝓜, μ ∉ I ∧ μ ∉ Iᶜ := by_contra fun q => by
    obtain ⟨μ, m, u⟩ : ∃ μ ∈ 𝓜, μ ∉ I := by_contra fun z => it (w902116 _ (by simpa using z))
    obtain ⟨ν, l, v⟩ : ∃ μ ∈ 𝓜, μ ∉ Iᶜ := by_contra fun z => ia.1 (compl_eq_top.1 (w902116 _ (by simpa using z)))
    have := w129671 (I := I)
    exact (w163234 𝔤 H r b E _ (hM μ m).1 _ (hM ν l).1 (hM μ m).2 (hM ν l).2 (w358304 (f := 𝔲.incl.comp I.incl) (fun z =>
      congrArg Subtype.val ((lie_skew μ z.1).symm.trans (neg_eq_zero.2 (v888293 z.2 (by_contra fun t => q ⟨μ, m, u, t⟩)))))
      ⟨ν, by_contra fun t => q ⟨ν, l, t, v⟩⟩)).elim (fun z => u ((Subtype.ext z : μ = 0) ▸ zero_mem I))
      fun z => v ((Subtype.ext z : ν = 0) ▸ zero_mem _)
  obtain ⟨y, a, a'⟩ := v989340 I μ
  have w253539 : y ≠ 0 := fun z => v (by simpa [z] using a')
  have w223984 : μ - y ≠ 0 := fun z => u (sub_eq_zero.1 z ▸ a)
  obtain ⟨n, n1, w570428, w074350⟩ := s μ m y I a a' w253539
  obtain ⟨n', w456038, w475049, w303567⟩ := s μ m _ Iᶜ a' (by simpa using a) w223984
  have e : n + n' = N (p ⟨μ, m⟩) (p ⟨μ, m⟩) := Rat.cast_injective (α := ℂ) (mul_right_cancel₀ d0 (by
    rw [← w451517 _ _ _ _ (p1 _) (p1 _), Rat.cast_add, add_mul, ← n1, ← w456038]; simp))
  have l := h.v042171 (T.2.2.2.resolve_left no).2.1 (p2 ⟨μ, m⟩)
  push_cast at l
  replace l : n + n' ≤ 3 / 2 := l.elim (fun l => by linarith) fun l => by linarith [l.2]
  have sp : ∀ {K : LieIdeal ℂ 𝔲} {y}, y ∈ K → LieSubmodule.lieSpan ℂ 𝔲 {y} ≤ K := fun k =>
    LieSubmodule.lieSpan_le.2 (Set.singleton_subset_iff.2 k)
  exact w223984 (w895919 r' nb (sp a') (fun z k => w074350 (by linarith) z (((ia.le_iff.1 (sp a)).resolve_left fun e => w253539 (e.le
    (LieSubmodule.subset_lieSpan rfl))).ge k)) (by simpa only [compl_compl] using w303567 (by linarith)) (LieSubmodule.subset_lieSpan rfl))
theorem w468354 : w831905 := w920718 LT.R.w304814 LT.R.w612995

end w581521.w260135.X
