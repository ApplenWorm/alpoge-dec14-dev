module
public import P.M24849
public import P.M44952
public import P.M20337

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.v587466

variable {R K ι ν κ θ : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

theorem w159633 (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (y : ι → K) (m : ℕ) :
    Module.finrank (v108557 K h) (w189907 (v108557 K h) y m) = Module.finrank R (w189907 R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : IsLocalization.Away h (v108557 K h) := w407581 hinj hh
  have hp : Submonoid.powers h ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hh
  rw [IsLocalization.finrank_eq (v108557 K h) (Submonoid.powers h) hp]
  let f : w189907 R y m →ₗ[R] w189907 (v108557 K h) y m :=
    { toFun := fun t => ⟨t, w603226 (B' := v108557 K h) y m t.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : IsLocalizedModule (Submonoid.powers h) f :=
    { map_units := fun v => by
        obtain ⟨w, hw⟩ := (IsLocalization.map_units (v108557 K h) v).exists_left_inv
        rw [Module.End.isUnit_iff]
        refine ⟨fun a b hab => ?_, fun b => ⟨w • b, ?_⟩⟩
        · have e := congrArg (w • ·) hab
          simp only [Module.algebraMap_end_apply, ← algebraMap_smul (v108557 K h) (v : R), smul_smul, hw,
            one_smul] at e
          exact e
        · simp only [Module.algebraMap_end_apply, ← algebraMap_smul (v108557 K h) (v : R), smul_smul,
            mul_comm _ w, hw, one_smul]
      surj := fun t => by
        obtain ⟨s, hs, hst⟩ := w768850 (Submonoid.powers h) y m t.2
        exact ⟨(⟨_, hst⟩, ⟨s, hs⟩), Subtype.ext rfl⟩
      exists_of_eq := fun {a b} hab => ⟨1, by
        have e : (a : K) = b := congrArg (fun z : w189907 (v108557 K h) y m => (z : K)) hab
        rw [one_smul, one_smul]
        exact Subtype.ext e⟩ }
  exact IsLocalizedModule.finrank_eq (Submonoid.powers h) f hp

theorem w198188 [Finite ι] (hinj : Function.Injective (algebraMap R K)) {y : ι → K} (c : ι) (hc : y c ≠ 0)
    (m : ℕ) : 0 < Module.finrank R (w189907 R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Module.Finite R (w189907 R y m) := Module.Finite.iff_fg.2 (w956448 y m)
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨y c ^ m, w067839 y c m⟩, fun h0 => pow_ne_zero m hc (congrArg Subtype.val h0)⟩

theorem w780139 {A : Type} [Field A] {y : ι → K} (hy : ∀ a, y a ≠ 0) (x : R →+* A)
    (s : Algebra.adjoin R (Set.range y) →ₐ[R] R) (c : ι) (hc : x (s ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩) ≠ 0) :
    ∃ e : w667821 R y c →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  classical
  let u : Algebra.adjoin R (Set.range y) := ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
  have hθ : ∀ v : Submonoid.powers u, IsUnit ((Algebra.adjoin R (Set.range y)).val (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c]
  have hχ : ∀ v : Submonoid.powers u, IsUnit ((x.comp (s : Algebra.adjoin R (Set.range y) →+* R)) (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow]
    exact (isUnit_iff_ne_zero.2 hc).pow n
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  let θ : Localization.Away u →ₐ[R] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →+* A := IsLocalization.lift hχ
  have w589210 : ∀ (a : Algebra.adjoin R (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin R (Set.range y)) : K) := by
    intro a v
    have w573381 : ((v : Algebra.adjoin R (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff w573381]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin R (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) z
    rw [w589210, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : a = 0 := Subtype.ext hz
      simp [this]
    · exact absurd hz (hθ v).ne_zero
  have hle : w667821 R y c ≤ θ.range := by
    rw [w667821, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.Away u)
      (⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin R (Set.range y)) u₁, (w589210 _ _ :)⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)).toRingHom, fun b => ?_⟩
  change χ ((e.symm.toAlgHom.comp (Subalgebra.inclusion hle)) (algebraMap R _ b)) = x b
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range y)) (Localization.Away u),
    IsLocalization.lift_eq]
  simp

theorem w598783 [CharZero K] {B : Type} [CommRing B] [Algebra B K] [FaithfulSMul B K]
    [IsNoetherianRing B] [Fintype ι] [LinearOrder ι] [Finite ν] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (P : w126505 B ν g y) (P' : w126505 (w201531 B K) ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.w526046 = P.w526046) (w573381 : P'.volume = P.volume) (c₀ : ι)
    (hf : P'.v577474 c₀) (w387345 : w164717 (w201531 B K) y) (hg : w371276 (w201531 B K) y)
    (w114966 : ∀ 𝔪 : Ideal (w201531 B K), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (w201531 B K) (Set.range y) →ₐ[w201531 B K] w201531 B K,
        s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    {n₀ n r : ℕ} (hn₀ : ∀ (B' : Type) [CommRing B'] [Algebra (w201531 B K) B'] (q m : ℕ), n₀ ≤ m →
      v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := w201531 B K) y)) (Unit →₀ B'))
        (v100749.w058857 (RingHom.ker (aeval (R := w201531 B K) y)) (Unit →₀ B')) q m)
    (hn : n₀ ≤ n) (hp : Module.Projective B (w189907 B y n)) (hr : Module.finrank B (w189907 B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → w189907 B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → w189907 B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.w772129 hy j.1 j.2.1 c₀ (w378628 _ y (β b))⟩) := by
  have : IsNoetherianRing (w201531 B K) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) _ inferInstance
  exact w436616 hy P P' hd hc w573381 c₀ hf w387345
    (fun I => w467084 hy hg I (hn₀ _ 1 n hn))
    (fun I => w881436 hy hg I (hn₀ _ 0 n hn))
    (fun 𝔪 _ => w114966 𝔪 inferInstance) hp hr l hl

theorem w892743 (hS : v100749.w943614) [IsNoetherianRing R] [CharZero K] [Fintype ι]
    [LinearOrder ι] [Finite ν] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, y a ≠ 0) (w180603 : ∀ a, σ (y a) = y a) (c₀ : ι) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (w477261 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (v108557 K (h i)) (t a)) = ⊤)
    (P : ∀ i, w126505 (v108557 K (h i)) ν g y) (P' : ∀ i, w126505 (w201531 (v108557 K (h i)) K) ν g y)
    (hd : ∀ i j f, (P' i).deriv j f = (P i).deriv j f) (hc : ∀ i, (P' i).w526046 = (P i).w526046)
    (w573381 : ∀ i, (P' i).volume = (P i).volume) (hf : ∀ i, (P' i).v577474 c₀)
    (w387345 : ∀ i, w164717 (v108557 K (h i)) y) (w480449 : ∀ i, w164717 (w201531 (v108557 K (h i)) K) y)
    (hg : ∀ i, w371276 (v108557 K (h i)) y) (hg' : ∀ i, w371276 (w201531 (v108557 K (h i)) K) y)
    (w114966 : ∀ i (𝔪 : Ideal (w201531 (v108557 K (h i)) K)), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (w201531 (v108557 K (h i)) K) (Set.range y) →ₐ[w201531 (v108557 K (h i)) K]
        w201531 (v108557 K (h i)) K, s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) :
    ∃ (n r L d N : ℕ) (v : Fin L → (Fin (n + 2) → ι) → R)
      (l : ∀ i, Fin L → w189907 (v108557 K (h i)) y (n + 2) →ₗ[v108557 K (h i)] v108557 K (h i)), 0 < N ∧
      (∀ i (B' : Type) [CommRing B'] [Algebra (v108557 K (h i)) B'] (q m : ℕ), n ≤ m →
        v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := v108557 K (h i)) y)) (Unit →₀ B'))
          (v100749.w058857 (RingHom.ker (aeval (R := v108557 K (h i)) y)) (Unit →₀ B')) q m) ∧
      (∀ i, Module.Projective (v108557 K (h i)) (w189907 (v108557 K (h i)) y n)) ∧
      (∀ i, Module.finrank (v108557 K (h i)) (w189907 (v108557 K (h i)) y n) = r + 1) ∧
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨w383236 y γ, w378628 _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      (∀ i, ∃ s : Fin L → w189907 (v108557 K (h i)) y (n + 2), ∀ u, u = ∑ j, l i j u • s j) ∧
      ∀ i (A : Type) [Field A] (x : v108557 K (h i) →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
        LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l i j.2.2
          ⟨_, (P i).w772129 hy j.1 j.2.1 c₀ (w378628 _ y (β b))⟩) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have w482465 : ∀ i, IsNoetherianRing (v108557 K (h i)) := fun i => by
    have := w407581 hinj (hh i)
    exact IsLocalization.isNoetherianRing (Submonoid.powers (h i)) _ inferInstance
  have w982217 : ∀ i, IsNoetherianRing (w201531 (v108557 K (h i)) K) := fun i => by
    have := w482465 i
    exact IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (v108557 K (h i)) (nonZeroDivisors ℤ)) _
      inferInstance
  choose n₁ hn₁ using fun i => by
    have := w482465 i
    exact w777202 hS hy (hg i) (w387345 i)
  choose n₂ hn₂ using fun i => by
    have := w982217 i
    exact w777202 hS hy (hg' i) (w480449 i)
  set n := ∑ i, (n₁ i + n₂ i) with hn
  have hle : ∀ i, n₁ i + n₂ i ≤ n := fun i =>
    Finset.single_le_sum (f := fun i => n₁ i + n₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have w307406 : ∀ i (B' : Type) [CommRing B'] [Algebra (v108557 K (h i)) B'] (q m : ℕ), n ≤ m →
      v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := v108557 K (h i)) y)) (Unit →₀ B'))
        (v100749.w058857 (RingHom.ker (aeval (R := v108557 K (h i)) y)) (Unit →₀ B')) q m :=
    fun i B' _ _ q m hm => hn₁ i B' q m (by have := hle i; omega)
  have w424751 : ∀ i m, n ≤ m → Module.Projective (v108557 K (h i)) (w189907 (v108557 K (h i)) y m) := fun i m hm => by
    have := w482465 i
    exact w133229 hy (hg i) (w387345 i) fun B' _ _ => w307406 i B' 0 m hm
  obtain ⟨L, d, v, l, w624778, hlv, hls⟩ :=
    w806776 hinj σ hR y w180603 h hh t ht w477261 (n + 2) fun i => w424751 i _ (by omega)
  have hpos := w198188 hinj c₀ (hy c₀) n
  have hr : ∀ i, Module.finrank (v108557 K (h i)) (w189907 (v108557 K (h i)) y n) =
      Module.finrank R (w189907 R y n) - 1 + 1 := fun i => by
    rw [w159633 hinj (hh i)]
    omega
  choose N w595136 hN using fun i => by
    have := w482465 i
    exact w598783 hy (P i) (P' i) (hd i) (hc i) (w573381 i) c₀ (hf i) (w480449 i) (hg' i)
      (w114966 i) (hn₂ i) (by have := hle i; omega) (w424751 i n le_rfl) (hr i) (l i) (hls i)
  refine ⟨n, _, L, d, ∏ i, N i, v, l, Finset.prod_pos fun i _ => w595136 i, w307406, fun i => w424751 i n le_rfl, hr, w624778,
    hlv, hls, fun i A _ x hx => hN i A x fun h0 => hx ?_⟩
  rw [Nat.cast_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

end w439130.w611278
