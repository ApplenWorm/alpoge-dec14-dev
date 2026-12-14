import P.M45419

noncomputable section

open w439130.V.w052580

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w397855 (A : Subalgebra k K) (s : A) : Subalgebra k K where
  carrier := {y | ∃ n : ℕ, (s : K) ^ n * y ∈ A}
  mul_mem' := by
    rintro y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show (s : K) ^ (n + m) * (y * z) = ((s : K) ^ n * y) * ((s : K) ^ m * z) by ring]
    exact A.mul_mem hn hm
  add_mem' := by
    rintro y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show (s : K) ^ (n + m) * (y + z) =
      (s : K) ^ m * ((s : K) ^ n * y) + (s : K) ^ n * ((s : K) ^ m * z) by ring]
    exact A.add_mem (A.mul_mem (A.pow_mem s.2 m) hn) (A.mul_mem (A.pow_mem s.2 n) hm)
  algebraMap_mem' r := ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩

theorem w040128 {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (f : X →+* Y) (hf : Function.Injective f) (g : Z →+* Y) (hg : ∀ z, g z ∈ f.range) :
    ∃ h : Z →+* X, f.comp h = g := by
  let e : X ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun x y hxy => hf (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (g.codRestrict f.range hg), ?_⟩
  ext z
  have h := congrArg Subtype.val (e.apply_symm_apply (g.codRestrict f.range hg z))
  exact h

theorem w560224 {A B : Subalgebra k K} (hAB : A ≤ B) (t : A)
    (hB : ∀ y ∈ B, ∃ n : ℕ, (t : K) ^ n * y ∈ A) (I : Ideal A) {z : B}
    (hz : z ∈ I.map (Subalgebra.inclusion hAB).toRingHom) :
    ∃ (n : ℕ) (a : A), a ∈ I ∧ (t : K) ^ n * z = a := by
  classical
  rw [Ideal.map] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨0, a, ha, by simp⟩
  | zero => exact ⟨0, 0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha, hxa⟩ := hx
    obtain ⟨m, b, hb, hyb⟩ := hy
    refine ⟨n + m, t ^ m * a + t ^ n * b,
      I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb), ?_⟩
    push_cast
    rw [← hxa, ← hyb]
    ring
  | smul c x _ hx =>
    obtain ⟨n, a, ha, hxa⟩ := hx
    obtain ⟨m, hm⟩ := hB c c.2
    refine ⟨m + n, ⟨_, hm⟩ * a, I.mul_mem_left _ ha, ?_⟩
    rw [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← hxa]
    ring

theorem w105889 {A B : Subalgebra k K} (hAB : A ≤ B) (t : A)
    (hinv : (t : K)⁻¹ ∈ B) (hB : ∀ y ∈ B, ∃ n : ℕ, (t : K) ^ n * y ∈ A)
    (q : PrimeSpectrum A) (hq : t ∉ q.asIdeal) :
    ∃ Q : PrimeSpectrum B, Q.asIdeal.comap (Subalgebra.inclusion hAB).toRingHom = q.asIdeal := by
  classical
  have w846707 : (t : K) ≠ 0 := fun h =>
    hq (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  have hq' := q.isPrime
  have hcomap : (q.asIdeal.map (Subalgebra.inclusion hAB).toRingHom).comap
      (Subalgebra.inclusion hAB).toRingHom = q.asIdeal := by
    refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
    obtain ⟨n, a, ha, hxa⟩ :=
      w560224 hAB t hB q.asIdeal (Ideal.mem_comap.mp hx)
    have e : t ^ n * x = a := Subtype.ext (by simpa using hxa)
    rcases hq'.mem_or_mem (e ▸ ha) with h | h
    · exact absurd (hq'.mem_of_pow_mem n h) hq
    · exact h
  refine ⟨⟨q.asIdeal.map (Subalgebra.inclusion hAB).toRingHom, ?_⟩, hcomap⟩
  refine ⟨fun htop => hq'.ne_top ?_, fun {y z} hyz => ?_⟩
  · rw [← hcomap, htop, Ideal.comap_top]
  · obtain ⟨m, hm⟩ := hB y y.2
    obtain ⟨l, hl⟩ := hB z z.2
    obtain ⟨n, a, ha, w140611⟩ := w560224 hAB t hB q.asIdeal hyz
    have key : t ^ n * ((⟨_, hm⟩ : A) * ⟨_, hl⟩) = t ^ (m + l) * a := by
      apply Subtype.ext
      push_cast
      rw [← w140611]
      push_cast
      ring
    have hmem : (⟨_, hm⟩ : A) * ⟨_, hl⟩ ∈ q.asIdeal := by
      have h0 : t ^ n * ((⟨_, hm⟩ : A) * ⟨_, hl⟩) ∈ q.asIdeal := key ▸ q.asIdeal.mul_mem_left _ ha
      rcases hq'.mem_or_mem h0 with h | h
      · exact absurd (hq'.mem_of_pow_mem n h) hq
      · exact h
    have back : ∀ (w : B) (p : ℕ) (hp : (t : K) ^ p * w ∈ A), (⟨_, hp⟩ : A) ∈ q.asIdeal →
        w ∈ q.asIdeal.map (Subalgebra.inclusion hAB).toRingHom := by
      intro w p hp hw
      have e : w = (⟨(t : K)⁻¹, hinv⟩ : B) ^ p * (Subalgebra.inclusion hAB).toRingHom ⟨_, hp⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Subalgebra.coe_inclusion]
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ w846707), one_mul]
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hw)
    rcases hq'.mem_or_mem hmem with h | h
    · exact Or.inl (back y m hm h)
    · exact Or.inr (back z l hl h)

theorem w036483 (A : Subalgebra k K) (s : A) :
    ∀ y ∈ A ⊔ Algebra.adjoin k {(s : K)⁻¹}, ∃ n : ℕ, (s : K) ^ n * y ∈ A := by
  intro y hy
  have hle : A ⊔ Algebra.adjoin k {(s : K)⁻¹} ≤ w397855 A s := by
    refine sup_le (fun x hx => ⟨0, by simpa using hx⟩) (Algebra.adjoin_le ?_)
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, ?_⟩
    by_cases h : (s : K) = 0
    · simp [h]
    · rw [pow_one, mul_inv_cancel₀ h]
      exact A.one_mem
  exact hle hy

theorem w761850 (Z : v827334 k K) (j j' : Fin (Z.M + 1)) :
    ∀ y ∈ Z.w667821 j ⊔ Z.w667821 j', ∃ n : ℕ, (Z.x j' / Z.x j) ^ n * y ∈ Z.w667821 j := by
  intro y hy
  have hs : Z.x j' / Z.x j ∈ Z.w667821 j := Algebra.subset_adjoin ⟨j', rfl⟩
  have hle : Z.w667821 j ⊔ Z.w667821 j' ≤
      Z.w667821 j ⊔ Algebra.adjoin k {((⟨_, hs⟩ : Z.w667821 j) : K)⁻¹} := by
    refine sup_le le_sup_left (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    have hi : Z.x i / Z.x j ∈ Z.w667821 j := Algebra.subset_adjoin ⟨i, rfl⟩
    have e : Z.x i / Z.x j' = Z.x i / Z.x j * (Z.x j' / Z.x j)⁻¹ := by
      have := Z.x_ne j
      have := Z.x_ne j'
      field_simp
    change Z.x i / Z.x j' ∈ _
    rw [e]
    exact Subalgebra.mul_mem _ (le_sup_left (a := Z.w667821 j) hi)
      (le_sup_right (a := Z.w667821 j) (Algebra.subset_adjoin rfl))
  exact w036483 (Z.w667821 j) ⟨_, hs⟩ y (hle hy)

theorem w944990 {A A' : Subalgebra k K} (w188998 : A ≤ A') {ι : Type} (u : ι → K)
    (hu : ∀ m, u m ∈ A') (a : A) (hua : ∀ m, u m * a ∈ A)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u))
    {R : Type} [CommRing R] {ψ₁ ψ₂ : A' →+* R}
    (h : ψ₁.comp (Subalgebra.inclusion w188998).toRingHom =
      ψ₂.comp (Subalgebra.inclusion w188998).toRingHom)
    (ha : ψ₁ (Subalgebra.inclusion w188998 a) ∈ nonZeroDivisors R) : ψ₁ = ψ₂ := by
  have hle : ∀ y ∈ Algebra.adjoin A (Set.range u), y ∈ A' := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact hu m
    | algebraMap x => exact w188998 x.2
    | add x y _ _ hx hy => exact A'.add_mem hx hy
    | mul x y _ _ hx hy => exact A'.mul_mem hx hy
  have hA : ∀ x : A, ψ₁ (Subalgebra.inclusion w188998 x) = ψ₂ (Subalgebra.inclusion w188998 x) :=
    fun x => RingHom.congr_fun h x
  have hsplit : ∀ m, (⟨u m, hu m⟩ : A') * Subalgebra.inclusion w188998 a =
      Subalgebra.inclusion w188998 ⟨u m * a, hua m⟩ := fun m => Subtype.ext (by simp)
  have key : ∀ m, ψ₁ ⟨u m, hu m⟩ = ψ₂ ⟨u m, hu m⟩ := by
    intro m
    have e : (ψ₁ ⟨u m, hu m⟩ - ψ₂ ⟨u m, hu m⟩) * ψ₁ (Subalgebra.inclusion w188998 a) = 0 := by
      rw [sub_mul, ← map_mul, hsplit, hA a, ← map_mul, hsplit, hA, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).2 _ e)
  ext ⟨y, hy⟩
  suffices H : ∀ x (hx : x ∈ Algebra.adjoin A (Set.range u)),
      ψ₁ ⟨x, hle x hx⟩ = ψ₂ ⟨x, hle x hx⟩ from H y (hgen y hy)
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact key m
  | algebraMap x => exact hA x
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, hle _ (add_mem hx hy)⟩ : A') = ⟨x, hle x hx⟩ + ⟨y, hle y hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, hle _ (mul_mem hx hy)⟩ : A') = ⟨x, hle x hx⟩ * ⟨y, hle y hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]

theorem w743689 {A A' : Subalgebra k K} (w188998 : A ≤ A') {ι : Type} (u : ι → K)
    (w517706 : ∀ m, u m ∈ A') (a : A) (ha : (a : K) ≠ 0) (hua : ∀ m, u m * a ∈ A)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u))
    {R : Type} [CommRing R] (θ : A →+* R) (hθ : θ a ∈ nonZeroDivisors R) (s : ι → R)
    (hs : ∀ m, θ ⟨u m * a, hua m⟩ = s m * θ a) :
    ∃ ψ : A' →+* R, ψ.comp (Subalgebra.inclusion w188998).toRingHom = θ := by
  classical
  have haU : IsUnit (algebraMap A K a) := isUnit_iff_ne_zero.mpr (by simpa using ha)
  have ha0 : a ≠ 0 := fun h => ha (by rw [h]; rfl)
  let j : Localization.Away a →+* K := Localization.awayLift (algebraMap A K) a haU
  have w883547 : ∀ x : A, j (algebraMap A (Localization.Away a) x) = x :=
    fun x => IsLocalization.lift_eq _ _
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro l hl
    obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) l
    have h1 := congrArg j (IsLocalization.mk'_spec (Localization.Away a) x y)
    rw [map_mul, hl, zero_mul, w883547] at h1
    have hx : x = 0 := Subtype.ext h1.symm
    simp [hx, IsLocalization.mk'_zero]
  have w586463 : Function.Injective (algebraMap R (Localization.Away (θ a))) :=
    IsLocalization.injective (Localization.Away (θ a)) (Submonoid.powers_le.mpr hθ)
  let Φ : Localization.Away a →+* Localization.Away (θ a) := Localization.awayMap θ a
  have hΦ : ∀ x : A, Φ (algebraMap A (Localization.Away a) x) =
      algebraMap R (Localization.Away (θ a)) (θ x) := fun x => IsLocalization.map_eq _ _
  have hunit : IsUnit (algebraMap R (Localization.Away (θ a)) (θ a)) :=
    IsLocalization.Away.algebraMap_isUnit (θ a)
  let T : Subring K := ((algebraMap R (Localization.Away (θ a))).range.comap Φ).map j
  have hT : ∀ y ∈ Algebra.adjoin A (Set.range u), y ∈ T := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have hspec := IsLocalization.mk'_spec (Localization.Away a) (⟨u m * a, hua m⟩ : A)
        (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
      refine ⟨IsLocalization.mk' (Localization.Away a) (⟨u m * a, hua m⟩ : A)
        (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a), ⟨s m, ?_⟩, ?_⟩
      · have h1 := congrArg Φ hspec
        rw [map_mul, hΦ, hΦ, hs, map_mul] at h1
        exact ((hunit.mul_left_inj).mp h1).symm
      · have h1 := congrArg j hspec
        rw [map_mul, w883547, w883547] at h1
        exact mul_right_cancel₀ ha h1
    | algebraMap x => exact ⟨algebraMap A (Localization.Away a) x, ⟨θ x, (hΦ x).symm⟩, w883547 x⟩
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  have hle : ∀ y ∈ A', y ∈ T := fun y hy => hT y (hgen y hy)
  obtain ⟨h1, w420040⟩ := w040128 j hj A'.val.toRingHom
    (fun y => by
      obtain ⟨l, _, e⟩ := hle y y.2
      exact ⟨l, e⟩)
  have w429981 : ∀ y : A', j (h1 y) = y := fun y => RingHom.congr_fun w420040 y
  obtain ⟨ψ, hψ⟩ := w040128 (algebraMap R (Localization.Away (θ a))) w586463 (Φ.comp h1)
    (fun y => by
      obtain ⟨l, hl, e⟩ := hle y y.2
      have e' : h1 y = l := hj (by rw [w429981, e])
      rw [RingHom.comp_apply, e']
      exact hl)
  refine ⟨ψ, ?_⟩
  ext x
  apply w586463
  have e1 := RingHom.congr_fun hψ (Subalgebra.inclusion w188998 x)
  have e2 : h1 (Subalgebra.inclusion w188998 x) = algebraMap A (Localization.Away a) x :=
    hj (by rw [w429981, w883547]; rfl)
  refine e1.trans ?_
  rw [RingHom.comp_apply, e2, hΦ]

structure w941028 (Y : v827334 k K) where
  R : ℕ
  e : ℕ
  g : Fin (R + 1) → K
  w637925 : ∀ l, g l ≠ 0
  a : ∀ b, Fin (R + 1) → Y.w667821 b
  w265503 : ∀ b l, (a b l : K) = g l / Y.x b ^ e

namespace w941028

variable {Y : v827334 k K} (G : w941028 Y)

def v798633 : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin ((Y.M + 1) * G.R + Y.M + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem w968693 : G.v798633 (0, 0) = 0 := by
  ext
  simp [v798633, finProdFinEquiv]

def v452872 : v827334 k K where
  M := (Y.M + 1) * G.R + Y.M
  x j := Y.x (G.v798633.symm j).1 * G.g (G.v798633.symm j).2 / G.g 0
  x_zero := by
    rw [show G.v798633.symm 0 = (0, 0) from G.v798633.symm_apply_eq.mpr G.w968693.symm]
    rw [Y.x_zero, one_mul]
    exact div_self (G.w637925 0)
  x_ne := by
    intro j
    exact div_ne_zero (mul_ne_zero (Y.x_ne _) (G.w637925 _)) (G.w637925 0)
  w501751 := by
    rw [eq_top_iff, ← Y.w501751]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨i, rfl⟩
    refine ⟨G.v798633 (i, 0), ?_⟩
    simp [mul_div_assoc, div_self (G.w637925 0)]

theorem w235792 (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) :
    G.v452872.x (G.v798633 (i, l)) = Y.x i * G.g l / G.g 0 := by
  simp [v452872]

theorem w938526 (i i' : Fin (Y.M + 1)) (l m : Fin (G.R + 1)) :
    G.v452872.x (G.v798633 (i', m)) / G.v452872.x (G.v798633 (i, l)) =
      Y.x i' / Y.x i * (G.g m / G.g l) := by
  rw [w235792, w235792]
  have := Y.x_ne i
  have := Y.x_ne i'
  have := G.w637925 l
  have := G.w637925 m
  have := G.w637925 0
  field_simp

theorem w914958 (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : (G.a i l : K) ≠ 0 := by
  rw [G.w265503]
  exact div_ne_zero (G.w637925 l) (pow_ne_zero _ (Y.x_ne i))

theorem v335169 (i : Fin (Y.M + 1)) (l m : Fin (G.R + 1)) :
    G.g m / G.g l * (G.a i l : K) = G.a i m := by
  rw [G.w265503, G.w265503]
  have := G.w637925 l
  have := pow_ne_zero G.e (Y.x_ne i)
  field_simp

theorem w188066 (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) :
    Y.w667821 i ≤ G.v452872.w667821 (G.v798633 (i, l)) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i', rfl⟩
  refine Algebra.subset_adjoin ⟨G.v798633 (i', l), ?_⟩
  change G.v452872.x (G.v798633 (i', l)) / G.v452872.x (G.v798633 (i, l)) = Y.x i' / Y.x i
  rw [G.w938526, div_self (G.w637925 l), mul_one]

theorem w237097 (i : Fin (Y.M + 1)) (l m : Fin (G.R + 1)) :
    G.g m / G.g l ∈ G.v452872.w667821 (G.v798633 (i, l)) := by
  refine Algebra.subset_adjoin ⟨G.v798633 (i, m), ?_⟩
  change G.v452872.x (G.v798633 (i, m)) / G.v452872.x (G.v798633 (i, l)) = G.g m / G.g l
  rw [G.w938526, div_self (Y.x_ne i), one_mul]

theorem w108173 (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) :
    ∀ y ∈ G.v452872.w667821 (G.v798633 (i, l)),
      y ∈ Algebra.adjoin (Y.w667821 i) (Set.range fun m => G.g m / G.g l) := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨⟨i', m⟩, rfl⟩ := G.v798633.surjective j
    change G.v452872.x (G.v798633 (i', m)) / G.v452872.x (G.v798633 (i, l)) ∈ _
    rw [G.w938526]
    have h1 : Y.x i' / Y.x i ∈ Y.w667821 i := Algebra.subset_adjoin ⟨i', rfl⟩
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (⟨_, h1⟩ : Y.w667821 i))
      (Algebra.subset_adjoin ⟨m, rfl⟩)
  | algebraMap r =>
    exact Subalgebra.algebraMap_mem _ (⟨_, (Y.w667821 i).algebraMap_mem r⟩ : Y.w667821 i)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end w941028

end w439130.w772194.w631018
