module
public import P.M42305
public import P.M81914
public import P.M62282
public import P.M37181

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.w056416 w439130.v587466 TensorProduct

section w513188

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (v108557 K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (v108557 K h) := Subalgebra.algebra _
instance (h : B) : Algebra (v108557 K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (w201531 B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (w201531 B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (w201531 B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (w667821 B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (w667821 B y c) := Subalgebra.algebra _

variable (B) in
def w164717 (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (w667821 B y c)

end w513188

variable {g M : ℕ}



def w369683 (g : ℕ) : w951984 g →+* w660187 g := w415910 g

theorem w574814 (F : w034115 g) :
    w369683 g (algebraMap (w034115 g) (w951984 g) F) = w837711 g F := by
  change w415910 g (algebraMap (w034115 g) (FractionRing (w034115 g)) F) = _
  rw [w415910, IsFractionRing.lift_algebraMap]
  rfl

theorem w335943 (z : ℂ) :
    w369683 g (algebraMap ℂ (w951984 g) z) = algebraMap ℂ (w660187 g) z := by
  change w369683 g (algebraMap (w034115 g) (w951984 g) (algebraMap ℂ (w034115 g) z)) = _
  rw [w574814, AlgHom.commutes]

def w900038 {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def w279972 {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : v160468.w114334 O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : v160468.w114334 O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => w900038 e (F.part i)
      w384447 := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.w384447]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem w619375 {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v w573381 hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, w573381 m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => w573381 m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := w573381 a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have w960052 : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact w960052 (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem w522838 {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def w613031.w815762 {c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (b : w613031 g M c B) :
    w613031 g M c (w201531 B (w660187 g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (w706277 B (w660187 g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (w034115 g)), ?_⟩
    have hn' : (n : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  w217001 := by
    have h := b.w217001.map (algebraMap B (w201531 B (w660187 g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  w023219 := b.w023219
  null a := algebraMap B _ (b.null a)
  w332612 a := b.w332612 a
  minor E := algebraMap B _ (b.minor E)
  w171474 E := b.w171474 E
  w161953 := by
    rw [show Set.range (fun E => algebraMap B (w201531 B (w660187 g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.w161953, Ideal.map_top]
  w741979 s := by
    rw [show (fun a => algebraMap B (w201531 B (w660187 g)) (b.null a)) '' {a | w319653 a s} =
      algebraMap B _ '' (b.null '' {a | w319653 a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.w741979 s, Ideal.map_top]

namespace w651927

variable (T : w651927 g M)

def w199256 : T.cone.w708171 →+* w660187 g :=
  Ideal.Quotient.lift T.cone.I ((w415910 g).comp T.ρ) fun G hG => by
    rw [← T.w442869, RingHom.mem_ker] at hG
    exact (congrArg (w415910 g) hG).trans (map_zero _)

instance : Algebra T.cone.w708171 (w660187 g) := T.w199256.toAlgebra

theorem w968783 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 G) = w415910 g (T.ρ G) := rfl

theorem v598205 : Function.Injective (algebraMap T.cone.w708171 (w660187 g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : w415910 g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (w415910 g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.w442869 ▸ RingHom.mem_ker.2 hG)

theorem w643107 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 G) = w369683 g (T.ρ G) := rfl

theorem w686435 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    w369683 g (T.ρ G) = algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 G) := rfl

theorem w154615 (k : Fin T.r) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.v598205).2 fun h => T.w825449 k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def v796865 (N : ℕ) (k : Fin T.r) : T.cone.w708171 := T.cone.w353766 (C (N : ℤ) * T.ch k)

theorem w710961 (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.w708171 (w660187 g) (T.v796865 N k) =
      (N : w660187 g) * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) := by
  rw [v796865, show T.cone.w353766 (C (N : ℤ) * T.ch k) = T.cone.w353766 (C (N : ℤ)) * T.cone.w353766 (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.w708171 (w660187 g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem v983474 {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.v796865 N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.w708171 (w660187 g)) h
  rw [w710961, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.w154615 k) h'

abbrev w613535 (N : ℕ) (k : Fin T.r) : Type := v108557 (w660187 g) (T.v796865 N k)

abbrev w007564 (N : ℕ) (k : Fin T.r) : Type := w201531 (T.w613535 N k) (w660187 g)

theorem w068829 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.v796865 N k) (T.w613535 N k) :=
  w407581 T.v598205 (T.v983474 hN k)

def w004730 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.v036195 (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.w708171] T.w613535 N k :=
  haveI : IsLocalization.Away (T.cone.w353766 (C (N : ℤ) * T.ch k)) (T.w613535 N k) :=
    T.w068829 hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.w353766 (C (N : ℤ) * T.ch k))) _ _

theorem w189062 (N : ℕ) (k : Fin T.r) (x : T.cone.w708171) :
    algebraMap (T.w613535 N k) (w660187 g) (algebraMap T.cone.w708171 (T.w613535 N k) x) =
      algebraMap T.cone.w708171 (w660187 g) x := rfl

theorem w424684 (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.w613535 N k) (w660187 g)) := Subtype.val_injective

theorem w114933 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.w708171 (T.w613535 N k) (T.cone.w353766 (T.ch k))) := by
  have : IsLocalization.Away (T.cone.w353766 (C (N : ℤ) * T.ch k)) (T.w613535 N k) :=
    T.w068829 hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.w613535 N k) (T.cone.w353766 (C (N : ℤ) * T.ch k))
  rw [show T.cone.w353766 (C (N : ℤ) * T.ch k) = T.cone.w353766 (C (N : ℤ)) * T.cone.w353766 (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem w996608 {N : ℕ} (k : Fin T.r) (b : T.w613535 N k) :
    algebraMap (T.w613535 N k) (w660187 g) b ∈ (w415910 g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (w415910 g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem w993717 {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : w613031 g M T.c (T.w613535 N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.w353766 (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.w353766 (X (.inl (T.w693887.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.w068829 hN k
  let null : w935068 g M → T.w613535 N k :=
    fun a => algebraMap _ _ (T.cone.w353766 (X (.inl (T.w693887.symm a))))
  have w532567 : ∀ a, algebraMap (T.w613535 N k) (w660187 g) (null a) = w837711 g (w252331 M a) := by
    intro a
    rw [w189062, w643107, T.w527834, Equiv.apply_symm_apply, w574814]
  refine ⟨{
    injective := T.w424684 N k
    mem_range := T.w996608 k
    w217001 := ?_
    root := algebraMap _ _ (T.cone.w353766 T.root)
    w023219 := ?_
    null := null
    w332612 := w532567
    minor := fun E => algebraMap _ _ (T.cone.w353766 (T.D E))
    w171474 := ?_
    w161953 := w522838 (T.w004730 hN k) _ (T.w748187 N hN₀ k)
    w741979 := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.w613535 N k) (T.v796865 N k)
    have h2 : T.v796865 N k = 2 * T.cone.w353766 (C (m : ℤ) * T.ch k) := by
      rw [v796865, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.w708171 (T.w613535 N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [w189062, w643107, T.w898745, w335943]
  · intro E
    rw [w189062, w643107, T.w091052, map_mul, map_natCast, w574814]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.w042816 k
    have hch : algebraMap T.cone.w708171 (T.w613535 N k) (T.cone.w353766 (T.ch k)) =
        ∑ σ, (n σ : T.w613535 N k) * ∏ t, null (σ t) := by
      apply T.w424684 N k
      rw [w189062, w643107, hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, w574814, w890875]
      simp only [w532567, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.w114933 hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have w484628 := hn σ hσ
    let t : w935068 g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : w319653 (σ t) s := fun j => ⟨(w484628 t j).1, (w484628 t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem w952974 {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (w613031 g M T.c (T.w007564 N k)) :=
  ⟨(T.w993717 hN h k).choose.w815762⟩

theorem w408967 {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : w660187 g} :
    x ∈ w201531 (T.w613535 N k) (w660187 g) ↔ ∃ (m : ℕ) (F : w034115 g), F ∈ w666587 g M ∧
      x * w415910 g (T.ρ (T.ch k)) ^ m = w837711 g F := by
  have := T.w068829 hN k
  have hch := T.w154615 k
  have hN' : (N : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : w034115 g), F ∈ w666587 g M ∧
    x * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) ^ m = w837711 g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (w706277 _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.v796865 N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.w613535 N k) (w660187 g)) hr
    rw [map_mul, map_pow, w189062, w189062, w710961] at hr'
    obtain ⟨m', F, hF, w927910⟩ := T.w841136 G k
    have w807304 := congrArg (w369683 g) w927910
    rw [map_mul, map_pow, w574814, w686435, w686435] at w807304
    have hn' : (n : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k))) ^ j *
      algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) ^ m' * hb +
      algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) ^ m' * hr' + w807304
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.w442412 F hF
    have hG' : algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 G) = n * w837711 g F := by
      rw [w643107, hG, map_mul, map_natCast, w574814]
    have hn' : (n : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let w246035 : T.w613535 N k :=
      ⟨(algebraMap T.cone.w708171 (w660187 g) (T.v796865 N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : w660187 g)⁻¹ * algebraMap (T.w613535 N k) (w660187 g)
        (algebraMap _ _ (T.cone.w353766 G) * ((N : T.w613535 N k) * w246035) ^ m) ∈
          w201531 (T.w613535 N k) (w660187 g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.w613535 N k) (w660187 g) w246035 =
        ((N : w660187 g) * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.w708171 (w660187 g) (T.v796865 N k))⁻¹ = _
      rw [w710961]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, w189062, hG']
    have w984532 : (N : w660187 g) * ((N : w660187 g) *
        algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)))⁻¹ =
        (algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)))⁻¹ := by
      field_simp
    rw [w984532, ← hx, inv_pow]
    field_simp

theorem w942526 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.w613535 N k) (T.cone.w353766 (T.cone.W f))) = ⊤ :=
  w522838 (T.w004730 hN k) _ (T.w191880 N h k)

theorem w678195 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.w613535 N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.w004730 hN k).restrictScalars ℤ)

theorem w803696 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (v160468.w114334 ℤ
      (fun s => algebraMap _ (T.w613535 N k) (T.cone.w353766 (X (.inl (T.w693887.symm (T.w322887 f s))))))
      (algebraMap _ (T.w613535 N k) (T.cone.w353766 (T.cone.W f)))) :=
  ⟨w279972 ((T.w004730 hN k).restrictScalars ℤ) (T.w802952 N h k f hf)
    (fun _ => (T.w004730 hN k).commutes _) ((T.w004730 hN k).commutes _)⟩

theorem w266816 {σ : w660187 g →+* w660187 g}
    (hσ : ∀ (d : ℕ) (F : w034115 g), w912376 d F → σ (w837711 g F) = 2 ^ d * w837711 g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.v668546 d) :
    σ (algebraMap _ (w660187 g) (T.cone.w353766 G)) = 2 ^ d * algebraMap _ (w660187 g) (T.cone.w353766 G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.w828218 G d hG
  have h1 := congrArg (w369683 g) hPQ
  rw [map_mul, w574814, w574814] at h1
  have hQ' : w837711 g Q ≠ 0 := fun h0 => hQ (w116852 (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [w643107]
  have h3 : (σ (w369683 g (T.ρ G)) - 2 ^ d * w369683 g (T.ρ G)) * (2 ^ e * w837711 g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem w057380 {σ : w660187 g →+* w660187 g}
    (hσ : ∀ (d : ℕ) (F : w034115 g), w912376 d F → σ (w837711 g F) = 2 ^ d * w837711 g F)
    {d : ℕ} {r : T.cone.w708171}
    (hr : σ (algebraMap _ (w660187 g) r) = 2 ^ d * algebraMap _ (w660187 g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.v668546 d ∧ T.cone.w353766 G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.v668546 G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.v668546 m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.v668546 G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.v668546 d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.v598205 ?_⟩
  let y : ℕ → w660187 g := fun m =>
    algebraMap _ _ (T.cone.w353766 (weightedHomogeneousComponent T.cone.v668546 m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.w266816 hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.w708171 (w660187 g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have w317364 : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := w619375 σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with w424745
      · subst w424745
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, w317364, ← hx])
    d w317364
  simpa [sub_eq_zero] using h0

end w651927

end w439130.w611278
