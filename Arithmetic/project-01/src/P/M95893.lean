import P.M60607
import P.M86570
import P.M60051
import P.M51775

namespace w595962.v240081

open w242173.K w123946 Matrix w544855

namespace w840618

noncomputable def w688797 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (V (Fin n)) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

noncomputable def w627141 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℚ (w811617 (Fin n)) :=
  (Pi.basisFun ℚ (Fin n)).prod (Pi.basisFun ℚ (Fin n))

theorem w059473 {n : ℕ} (i : Fin n ⊕ Fin n) : v382633 (w627141 n i) = w688797 n i := by
  rcases i with i | i <;> ext j <;> simp [w627141, w688797, v382633, Pi.single_apply] <;> split_ifs <;> simp

theorem w356776 {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] {F G : V (Fin n) →ₗ[ℝ] M}
    (h : ∀ a, F (v382633 a) = G (v382633 a)) : F = G :=
  (w688797 n).ext fun i => by rw [← w059473, h]

noncomputable def w087061 {n m : ℕ} (f : w811617 (Fin n) →ₗ[ℚ] w811617 (Fin m)) : V (Fin n) →ₗ[ℝ] V (Fin m) :=
  (w688797 n).constr ℝ fun i => v382633 (f (w627141 n i))

theorem w533034 {n m : ℕ} (f : w811617 (Fin n) →ₗ[ℚ] w811617 (Fin m)) (a : w811617 (Fin n)) : w087061 f (v382633 a) = v382633 (f a) := by
  have : (w087061 f).restrictScalars ℚ ∘ₗ w313896 = w313896 ∘ₗ f :=
    (w627141 n).ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      change w087061 f (v382633 _) = v382633 _
      rw [w059473, w087061, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this a

noncomputable def w706245 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ) : V (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := w443008 Ω
  map_add' a b := by
    ext i
    simp [w443008, w040329, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [w443008, w040329, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.add_apply, RingHom.id_apply, Complex.real_smul]
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def w574846 (n : ℕ) : V (Fin n) →ₗ[ℝ] V (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym
    (fun a b c => by simp [sym, add_dotProduct]; ring)
    (fun t a b => by simp [sym, smul_dotProduct]; ring)
    (fun a b c => by simp [sym, dotProduct_add]; ring)
    (fun t a b => by simp [sym, dotProduct_smul]; ring)

def w496025 {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun := (M *ᵥ ·)
  map_add' := mulVec_add M
  map_smul' t x := by simpa using mulVec_smul M (t : ℂ) x

end w840618

open w840618 in
theorem w906425 : w840618 := by
  intro g k Γ X c p q c₀ hp hq
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ w829584 (Fin g)) : (c * k) • p l ∈ w829584 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    w294356 X.w499241 hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : w811617 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := w520211 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.w050415 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.v576004 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  have exponent : ∀ l ∈ w829584 (Fin h), (k * k * c) • l ∈ L := fun l hl => by
    change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (w308471 fun m hm => (w334296 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, w545593, hp.adjoint, keep, w436927]
  let Y : w544855 h (k * k * c) Γ := ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀,
    fun a ha => int a (X.le ha), exponent, fun σ => (law σ).1, fun σ => (law σ).2⟩
  have w872302 : w706245 X.Ω ∘ₗ w087061 φ = w496025 M ∘ₗ w706245 W := w356776 fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, w533034]
    exact linear b
  let χ : Hom Y X :=
    { w129731 := φ
      real := w087061 φ
      w871221 := w533034 φ
      linear := ⟨M, fun a => LinearMap.congr_fun w872302 a⟩
      lattice := fun _ ha => ha
      action := fun σ a a' e => by
        rw [← hι, ← hι, ← hu]
        exact congrArg ι e }
  have iso : (w574846 g).compl₁₂ (w087061 φ) (w087061 φ) = w574846 h := w356776 fun a => w356776 fun b => by
    rw [LinearMap.compl₁₂_apply, w533034, w533034]
    simp only [w574846, LinearMap.mk₂_apply]
    rw [w591926, w591926, isometry]
  have cover : w087061 φ ∘ₗ w087061 ψ = q := w356776 fun a => by
    simp only [LinearMap.comp_apply, w533034]
    rw [range, hq]
  exact ⟨h, lt, Y, χ, ⟨fun a b => DFunLike.congr_fun (DFunLike.congr_fun iso a) b, fun _ ha => ha⟩,
    fun x => ⟨w087061 ψ x, LinearMap.congr_fun cover x⟩⟩

end w595962.v240081
