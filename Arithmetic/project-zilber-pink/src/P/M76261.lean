import P.M49227

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 w581521.L
variable {D : w063846} {p : ℕ} {U : w508236 D.n}
theorem w767452 {v : w295602 D.n (w119390 p)} (h : ∀ q : w661628 p, (fun i => v i q) ∈ w769829 ℚ_[q.1.1] U) : v ∈ w294459 p U := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have k : ∀ x, LinearMap.toMatrix' (U.subtype ∘ₗ f) *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  generalize LinearMap.toMatrix' (U.subtype ∘ₗ f) = π at k
  have e : w342685 p π *ᵥ v = v := funext fun i => funext fun q => by
    have := w068516 (W := ⊥) (π.map Rat.cast - 1) (fun x m => by
      rw [sub_mulVec, w638779, one_mulVec, k, show f x = ⟨x, m⟩ from LinearMap.congr_fun hf ⟨x, m⟩, sub_self]
      exact zero_mem _) _ (h q)
    rw [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact congrFun ((w893220 q (w342685 p π) v).trans this) i
  rw [← e, show w342685 p π *ᵥ v = ∑ j, v j • w929975 p (π *ᵥ Pi.single j 1) from funext fun i => by
    simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm _ _).trans rfl]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.mem_of_eq_of_mem (k _) (f _).2, rfl⟩)
theorem w617192 {F : Type} [Field F] [CharZero F] (h : D.Sub U) {x : w295602 D.n F} (m : x ∈ w769829 F U) : ∀ y ∈ w769829 F U, ad D.L F x *ᵥ y ∈ w769829 F U :=
  w068516 _ fun y u => w605519 (L := D.L) x _ ▸ neg_mem (w068516 _ (fun z v => by rw [w549722, w638779]; exact w057460 (h y u z v)) x m)
theorem w114265 {n : ℕ} {F : Type} [Field F] {A : w427199 n F} {W : Submodule F (w295602 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (k : ℕ) :
    ∀ x ∈ W, A ^ k *ᵥ x ∈ W := w684524 h (pow_mem (Algebra.self_mem_adjoin_singleton F A) k)
theorem w344057 (grp : w993993) (w857745 : w260610) (wr : w074782) (w504903 : w345119) (w437977 : w870908) (keep : w421698) (w401430 : w700457) (w332982 : w851932.w851079) : w177507 :=
    fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, w857745⟩ := w857745 D C g w996693
  refine ⟨c1 + c2 + 3, by omega, fun p hp e eg hc r₀ U t y u γ θ N a 𝔱 x δ f pr h2 ne gen mk w573261 cg w510753 w456816 w488808 mt tγ w085608 w512468 w333905
    ⟨m, θ', m0, w583220, w693887⟩ => ?_⟩
  obtain ⟨w979360, G2, -, w172155, -⟩ := grp p e eg (by omega)
  obtain ⟨w596686, w800731⟩ := w857745 p e eg (by omega)
  have h3 : 3 < p := by omega
  have I := (w979360 e.w611110 (.inl (.inr rfl))).2
  have w109143 := fun g (m : g ∈ w234091 D p) => (w800731 g m).1
  obtain ⟨γ', w798844, l'⟩ := w172155 _ _ _ mk
  obtain rfl : γ = γ' := w773678 hp.out h3 fun M l => w206640.2 fun q =>
    (w206640.1 (w573261 M l.1 l.2.2) q).symm.trans (w206640.1 (l' M l.1 l.2.2) q)
  have w595534 := w618419 gen.1.2.2 fun a h => w445624 (gen.2.2.1 a h)
  have w454134 : Commute γ (w342685 p θ) := w876351 w456816.2.1 (w109143 _ w798844.1) (w040802 hp.out h3 w573261 (w401430 D C _ y u mk t w595534))
  have r := K.w282462 h3 w488808.1
  have l := K.w994853 h3 w488808.1
  have w465623 := (K.w520097 h3 w488808).1
  let φ := w391106 r l
  have w806037 : Function.Injective φ := fun z z' h => ((w109143 a w488808.1).1.mul_left_cancel ((w109143 _ w465623).1.mul_right_cancel h))
  have ta : ∀ g, w878625 a 𝔱 g ↔ ∀ q, ∀ z ∈ 𝔱, w122193 q (φ g) *ᵥ v516306 _ z = v516306 _ z := fun g =>
    ⟨fun h q z m => w852767.1 ((mulVec_mulVec _ _ _).symm.trans (h z m)) q,
      fun h z m => (mulVec_mulVec _ _ _).trans (w852767.2 fun q => h q z m)⟩
  have w587322 : ∀ α g, w342685 p α * a = a * g → φ g = w342685 p α := fun α g h => (congrArg (· * a⁻¹) h.symm).trans (by
    rw [mul_assoc, r, mul_one])
  have w441644 : ∀ g ∈ w234091 D p, φ g ∈ w234091 D p := fun g m => K.w893178 (K.w893178 w488808.1 m) w465623
  have φv : ∀ q g v, w122193 q g *ᵥ w122193 q a⁻¹ *ᵥ v = w122193 q a⁻¹ *ᵥ w122193 q (φ g) *ᵥ v := fun q g v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, show φ g = a * g * a⁻¹ from rfl, ← mul_assoc, ← mul_assoc, l, one_mul]
  have lv : ∀ q v, w122193 q a⁻¹ *ᵥ w122193 q a *ᵥ v = v := fun q v => by rw [mulVec_mulVec, ← map_mul, l, map_one, one_mulVec]
  obtain ⟨q₀, rfl⟩ : ∃ q₀ : w661628 p, q₀.1.1 = r₀ := ⟨⟨⟨r₀, pr⟩, ne⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := w456816.v908891 w332982 gen.1.1 w595534 m0 (A := w122193 q₀ γ ^ f) ((w454134.map (w122193 q₀)).pow_left f)
  have w146311 := w512468.mul (w583220.pow i)
  have w973590 : φ (γ ^ f * w342685 p θ ^ (m * i)) = w342685 p (δ * θ' ^ i) := by
    rw [map_mul, pow_mul, map_pow φ _ i, w587322 _ _ w333905, w587322 _ _ w693887, w439922, w904070]
  generalize δ * θ' ^ i = ρ at w146311 w973590
  have fx : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → ad D.L _ (v516306 _ (w684624 t)) *ᵥ w122193 q₀ a⁻¹ *ᵥ v516306 _ z = 0 ∧
      w122193 q₀ γ *ᵥ w122193 q₀ a⁻¹ *ᵥ v516306 _ z = w122193 q₀ a⁻¹ *ᵥ v516306 _ z := fun k w450000 z h => (hi k w450000 _ (by
    have := φv q₀ ((γ ^ f * w342685 p θ ^ (m * i)) ^ k) (v516306 _ z)
    rw [map_pow φ, w973590, ← w904070 ρ, w852767.1 ((w847931 _ z).trans (congrArg _ h)) q₀, map_pow, map_mul, map_pow, map_pow] at this
    exact this)).imp_right fun w => w173725 h2 (mul_pos w085608 w450000) (w670186 w573261 q₀ cg) (by rwa [pow_mul])
  have reg : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → z ∈ 𝔱 := fun k w450000 z h => (mt.2 z).2 fun w v => by
    have s := fx k w450000 w ((w146311.pow k).2.2 w v)
    have := w581732 q₀ w573261 w510753 s.1 (fx k w450000 z h).1 s.2 (fx k w450000 z h).2
    rw [← w954675.w059037 (w642197 (w109143 _ w465623) q₀).2, w549722, w638779, ← mulVec_zero (w122193 q₀ a⁻¹), ← w980255] at this
    exact w333926 (mulVec_injective_of_isUnit (w642197 (w109143 _ w465623) q₀).1 this)
  obtain ⟨t₀, m₀, w504903⟩ := w504903 D 𝔱 x mt
  have w613781 := fun g (m : g ∈ w234091 D p) (h : w878625 a 𝔱 g) q => w504903 _ _ (w642197 (w109143 _ (w441644 g m)) q) ((ta g).1 h q)
  have cm : ∀ g ∈ w234091 D p, ∀ g' ∈ w234091 D p, w878625 a 𝔱 g → w878625 a 𝔱 g' → g * g' = g' * g := fun g m g' m' h h' => w806037 (w652441 fun q => by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (w613781 g' m' h' q)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute (w613781 g m h q) (Commute.refl _)).symm)
  have w785716 : ∀ g ∈ w234091 D p, w878625 a 𝔱 g → g *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) := fun g m h => w852767.2 fun q =>
    w456816.v062926 (w642197 (w109143 g m) q) m0 (by
      have := congrArg (w122193 q) (cm g m _ (w905408 (K.w803180 w456816.1) _) h ((ta _).2 fun q z v => by
        rw [w587322 _ _ w693887]; exact (w638779 _ z).trans (congrArg _ (w583220.2.2 z v))))
      rwa [map_mul, map_mul, map_pow] at this)
  have w753228 : ∀ q, ∀ z ∈ 𝔱, w122193 q a⁻¹ *ᵥ v516306 _ z ∈ w769829 _ U := fun q z v => by
    rw [← inv_eq_right_inv (A := w122193 q a) (B := w122193 q a⁻¹) (by rw [← map_mul, r, map_one])]
    refine w437977 D U y 𝔱 x ρ gen.1 gen.2.2.2.2 mt w146311 reg _ _ (w122193 q (γ ^ f * w342685 p θ ^ (m * i))) (w642197 (w109143 a w488808.1) q) ?_
      (fun z v => ?_) z v
    · rw [← map_mul, show ρ.map Rat.cast = w122193 q (w342685 p ρ) from rfl, ← map_mul, ← w973590, show φ _ = a * _ * a⁻¹ from rfl, mul_assoc, l,
        mul_one]
    · rw [map_mul, map_pow, map_pow, ← mulVec_mulVec, w012059 (show w122193 q (w342685 p θ) *ᵥ v516306 _ z = v516306 _ z from (w638779 θ z).trans
        (congrArg _ (pow_one θ ▸ ((w456816.2.2 1 one_pos).2 z).2 (gen.2.2.1 z v))))]
      exact w114265 (w684314 (keep D C _ y u U mk gen.1) w573261 q) f _ (w057460 v)
  refine ⟨⟨w488808, ⟨x, mt⟩, fun g n => ⟨⟨fun h => (ta g).2 fun q => (wr D 𝔱 x mt).1 ρ w146311 reg _ _
    (w596686 _ ((I _ ((I _ (w892388 w488808)).2.2 g n)).2.2 _ (w892388 (K.w520097 h3 w488808))) q) ?_, fun h => ⟨cm g (G2 n) γ w798844.1 h tγ,
      w876351 w456816.2.1 (w109143 g (G2 n)) (w785716 g (G2 n) h)⟩⟩, fun g' m' => cm g (G2 n) g' (G2 m')⟩⟩,
    fun z v => w767452 fun q => w893220 q _ _ ▸ w753228 q z v, fun g m h => ⟨w785716 g (G2 m) h, fun z v => w767452 fun q => ?_⟩⟩
  · have := (((Commute.pow_right h.1 f).mul_right (Commute.pow_right h.2 (m * i))).map φ).map (w122193 q)
    rwa [w973590] at this
  rw [w893220, ← lv q fun i => w929975 p z i q, φv]
  exact w684524 (W := (w769829 _ U).comap (w122193 q a⁻¹).mulVecLin) (fun x w => show w122193 q a⁻¹ *ᵥ _ ∈ w769829 _ U by
    rw [w954675.w059037 (w642197 (w109143 _ w465623) q).2]; exact w617192 gen.1.2.1 (w753228 q t₀ m₀) _ w) (w613781 g (G2 m) h q) _
      (show w122193 q a⁻¹ *ᵥ _ ∈ w769829 _ U by rw [lv]; exact w057460 v)

end w581521.w380013.A
