module
public import P.M11396

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

private theorem w544847 {A S A' S' : Type} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing A'] [CommRing S'] [Algebra A' S'] (f : S →+* S') {s : Set S}
    {t : Subalgebra A' S'} (hA : ∀ a, f (algebraMap A S a) ∈ t) (hs : ∀ x ∈ s, f x ∈ t) {x : S}
    (hx : x ∈ Algebra.adjoin A s) : f x ∈ t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

section Inclusion

variable {B B' K ι : Type} [CommRing B] [CommRing B'] [Field K] [Algebra B K] [Algebra B' K]
  {β : B →+* B'}

private theorem v384259 (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b)
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin B s) : x ∈ Algebra.adjoin B' s :=
  w544847 (RingHom.id K) (fun b => hβ b ▸ algebraMap_mem _ (β b))
    (fun _ h => Algebra.subset_adjoin h) hx

private def w124929 (y : ι → K) (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) :
    w208618 B y →+* w208618 B' y :=
  RingHom.codRestrict (w208618 B y).val.toRingHom (w208618 B' y) fun v => v384259 hβ _ v.2

private theorem w864063 (y : ι → K)
    (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) (b : B) :
    w124929 y hβ (algebraMap B (w208618 B y) b) = algebraMap B' (w208618 B' y) (β b) :=
  Subtype.ext (hβ b).symm

end Inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

omit [Algebra R B] in
private theorem w498142 {𝒟 : w857924 F B T} (w418967 : ∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v)
    (a : Fin g) (t : T) (v : w208618 B F.coord) : 𝒟.field a (t ⊗ₜ v) = t ⊗ₜ 𝒟.w452204 a v := by
  have h := 𝒟.w056959 a v
  rw [w418967, w418967] at h
  rw [← mul_one t, ← smul_eq_mul, ← smul_tmul', Derivation.map_smul, h, smul_tmul', smul_eq_mul]

private theorem w522513 (π : w689945 F B) (i : Fin g) : IsUnit (π.v668546 i) := by
  unfold w689945.v668546 w678951
  split_ifs
  exacts [isUnit_one, π.w401934]

private theorem w570469 {B' : Type} [CommRing B'] [Algebra R B'] [Algebra B' K] (π : w689945 F B)
    (π' : w689945 F B') (E : Fin g → F.w400530) (i : Fin g) (f : K) :
    π'.w382116.field E i f = π.w382116.field E i f := by
  simp_rw [w126505.w701315, π.w294797, π'.w294797, π.w877620, π'.w877620,
    π.deriv_eq, π'.deriv_eq]

theorem w068778 : w816183 := by
  intro hI hL hC R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 w767104 β j hβ hj hs hs'
  obtain ⟨-, w418967, hlc, hch, w937357, -, w291879⟩ := hs
  obtain ⟨-, w532387, w868510, w374706, w936892, -, w861884⟩ := hs'
  set incl := w124929 F.coord (β := (β : B →+* B')) hβ
  obtain ⟨ψ, hψ⟩ := hL B T (w208618 B F.coord) (T' ⊗[B'] w208618 B' F.coord)
    ((algebraMap T' _).comp j) (Algebra.TensorProduct.includeRight.toRingHom.comp incl)
    fun b => by
      simp only [RingHom.comp_apply, hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, incl,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := T'), smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (w864063 F.coord hβ b).symm
  have hψ' : ∀ t v, ψ (t ⊗ₜ v) = j t ⊗ₜ incl v := fun t v => by
    rw [hψ]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have w721131 : ∀ a, Units.map ψ.toMonoidHom (w191057 F B T a) = w191057 F B' T' a :=
    fun a => Units.ext <| (hψ' 1 _).trans (by rw [map_one]; rfl)
  have halg : ∀ r, ψ (algebraMap T _ r) = algebraMap T' _ (j r) := fun r => by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hψ' r 1
  have hU : ∀ b, IsUnit (π'.v668546 b * (β : B →+* B') (π.w382116.minor π.base)) :=
    fun b => (w522513 π' b).mul (π.w401934.map _)
  obtain ⟨m, hm⟩ : ∃ m : Fin g → Fin g → B', ∀ b i, m b i =
      Ring.inverse (π'.v668546 b * (β : B →+* B') (π.w382116.minor π.base)) *
        (β : B →+* B') (π.v010477 π'.base b i) := ⟨_, fun _ _ => rfl⟩
  have w639332 : ∀ b a, algebraMap B' K (π'.v668546 b * (β : B →+* B') (π.w382116.minor π.base)) *
      algebraMap B' K (m b a) = algebraMap B K (π.v010477 π'.base b a) := fun b a => by
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul,
      AlgHom.coe_toRingHom, hβ]
  have w036682 : ∀ b v, w767104.w452204 b (incl v) = ∑ a, m b a • incl (𝒟.w452204 a v) := by
    intro b v
    apply Subtype.ext
    apply mul_left_cancel₀ ((hU b).map (algebraMap B' K)).ne_zero
    have hsum : algebraMap B' K (π'.v668546 b * (β : B →+* B') (π.w382116.minor π.base)) *
        ((∑ a, m b a • incl (𝒟.w452204 a v) : w208618 B' F.coord) : K) =
          ∑ a, algebraMap B K (π.w382116.minor (Function.update π'.base b (π.base a))) *
            π.w382116.field π.base a v := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc, w639332, w689945.v010477, map_mul,
        mul_assoc, ← w291879 a v]
      rfl
    rw [hsum, ← (hI B K _ _ g F.coord π.w382116 π.injective).1 π.base π'.base b v, map_mul,
      mul_comm (algebraMap B' K _), mul_assoc, w861884, AlgHom.coe_toRingHom, hβ, w570469 π π']
    rfl
  refine ⟨{
      w830426 := j
      onFun := ψ
      matrix := fun b i => algebraMap B' T' (m b i)
      w333324 := halg
      w934828 := fun c z hz => ?_
      w560113 := fun c => ?_
      w162249 := fun b z => ?_
      onBase := β
      w582446 := incl
      w938420 := w864063 F.coord hβ
      w891717 := fun v => by rw [w418967, w532387, hψ', map_one]
      w321831 := fun c v w573381 => ?_ }, rfl, rfl, fun _ => rfl, hψ', fun b i => ?_⟩
  · rw [hch] at hz
    rw [w374706]
    refine w544847 ψ (fun r => halg r ▸ algebraMap_mem _ _) ?_ hz
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨a, ?_⟩
    beta_reduce
    rw [← w721131 a, ← w721131 c, ← map_inv, ← map_mul]
    rfl
  · rw [w937357, w936892, ← w721131 c, ← map_inv]
    rfl
  · induction z with
    | tmul t v =>
      rw [hψ', w498142 w532387, w036682, tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [w498142 w418967, hψ', smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · rw [hlc] at w573381
    rw [w868510]
    exact ((hC B' K _ F.coord F.w867504 F.origin).1 c _).2
      (v384259 hβ _ (((hC B K _ F.coord F.w867504 F.origin).1 c v).1 w573381))
  · dsimp only
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul]

end w439130.w611278.w141474
