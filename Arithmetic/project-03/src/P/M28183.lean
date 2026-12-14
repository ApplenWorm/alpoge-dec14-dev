module
public import P.M94703
public import P.M52652

@[expose] public section

noncomputable section

namespace w439130.w250134

open IntermediateField Module w563048.V w655421

variable (F : Type) {K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]

def v124024 (x : K) (n : ℕ) : Submodule F K :=
  ((w943667 k (algebraMap K L x) n).restrictScalars F).comap (IsScalarTower.toAlgHom F K L).toLinearMap

variable {F k L}

theorem v067581 {x h : K} {n : ℕ} :
    h ∈ v124024 F k L x n ↔ algebraMap K L h ∈ w943667 k (algebraMap K L x) n := Iff.rfl

variable [IsAlgClosed k] [w523590 k L]

omit [IsAlgClosed k] [w523590 k L] in
theorem w720565 {x h h' : K} {m n : ℕ} (hh : h ∈ v124024 F k L x m) (hh' : h' ∈ v124024 F k L x n) :
    h * h' ∈ v124024 F k L x (m + n) := by
  rw [v067581, map_mul]
  unfold w943667 at *
  rw [Nat.cast_add, add_smul]
  exact w491780 hh hh'

omit [IsAlgClosed k] [w523590 k L] in
theorem w079309 {x : K} {m n : ℕ} {h : Fin m → K} (hh : ∀ i, h i ∈ v124024 F k L x n) :
    ∏ i, h i ∈ v124024 F k L x (n * m) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_zero, v067581, map_one]
    exact fun P => by simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, show n * (m + 1) = n + n * m by ring]
    exact w720565 (hh 0) (ih fun i => hh i.succ)

variable [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

omit [IsGalois F k] [CharZero F] in
variable (F K k L) in
include k L in
theorem w450066 : ∃ x : K, Transcendental F x := by
  by_contra hK
  push Not at hK
  obtain ⟨t, ht, -⟩ := w034299 (k := k) (F := L)
  have hle : ⊤ ≤ algebraicClosure k L := by
    rw [← w607619 k L (adjoin_univ F K), adjoin_le_iff]
    rintro _ ⟨y, -, rfl⟩
    rw [SetLike.mem_coe, mem_algebraicClosure_iff]
    by_contra h
    exact hK y ((w621115 k L).1 h)
  exact ht (mem_algebraicClosure_iff.1 (hle (mem_top (x := t))))

omit [IsAlgClosed k] [IsGalois F k] in
variable (k L) in
theorem w798476 {x : K} (hx : Transcendental F x) : w903725 k (algebraMap K L x) := by
  have ht := (w621115 k L).2 hx
  have := w275895 ht
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : CharZero k⟮algebraMap K L x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact ⟨ht, inferInstance⟩

omit [IsAlgClosed k] [IsGalois F k] [CharZero F] in
variable (k L) in
include k L in
theorem w387414 {x : K} (hx : Transcendental F x) : FiniteDimensional F⟮x⟯ K := by
  have := w275895 ((w621115 k L).2 hx)
  refine Module.finite_of_finrank_pos ?_
  rw [w692973 k L hx]
  exact Module.finrank_pos

omit [IsGalois F k] in
private theorem w813887 {x : K} [FiniteDimensional F⟮x⟯ K] (d : Derivation F K K)
    (hd : d x = 0) : d = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  let E : IntermediateField F K :=
    { carrier := {y | d y = 0}
      mul_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [Derivation.leibniz, ha, hb]
      add_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [ha, hb]
      algebraMap_mem' := fun c => d.map_algebraMap c
      inv_mem' := fun a (ha : d a = 0) => by simp [Derivation.leibniz_inv, ha] }
  have hE : ∀ c : F⟮x⟯, d c = 0 := fun c => (adjoin_simple_le_iff.2 (show x ∈ E from hd)) c.2
  let d' : Derivation F⟮x⟯ K K := Derivation.mk'
    { toFun := d, map_add' := d.map_add,
      map_smul' := fun c y => by simp [Algebra.smul_def, Derivation.leibniz, hE] }
    (fun a b => d.leibniz a b)
  ext y
  have hy := d'.map_aeval (minpoly F⟮x⟯ y) y
  rw [minpoly.aeval, map_zero] at hy
  exact (smul_eq_zero.1 hy.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable F⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _))

variable (k L) in
theorem w567621 {x : K} (hx : Transcendental F x) (f : K) :
    algebraMap K L (w093574 F x f) = w093574 k (algebraMap K L x) (algebraMap K L f) := by
  have hsep := w798476 k L hx
  have := w387414 k L hx
  set w444354 := w093574 k (algebraMap K L x)
  obtain ⟨act, hact⟩ := w892681 F K k L
  have hfix (f : K) : ∃ g : K, algebraMap K L g = w444354 (algebraMap K L f) := by
    refine (w197770 hact).1 fun s => ?_
    set φ := act s
    have hφ (c : k) : φ.symm (algebraMap k L c) = algebraMap k L (s.symm c) :=
      φ.injective (by rw [AlgEquiv.apply_symm_apply, hact, AlgEquiv.apply_symm_apply])
    have hφ' (c : k) : φ (algebraMap k L c) = algebraMap k L (s c) := hact s c
    let d' : Derivation k L L := Derivation.mk'
      { toFun := fun u => φ (w444354 (φ.symm u))
        map_add' := fun u v => by simp
        map_smul' := fun c u => by
          simp [Algebra.smul_def, hφ, hφ', Derivation.leibniz] }
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
    have h1 : d' = w444354 := by
      have h0 : d' (algebraMap K L x) = 1 := by
        simp [d', AlgEquiv.commutes, w444354, w853243 hsep]
      rw [w980338 hsep d', h0, one_smul]
    have h2 : d' (algebraMap K L f) = w444354 (algebraMap K L f) := by rw [h1]
    simpa [d', AlgEquiv.commutes] using h2
  choose g hg using hfix
  have hc (c : F) : w444354 (algebraMap K L (algebraMap F K c)) = 0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F k L, Derivation.map_algebraMap]
  let D : Derivation F K K := Derivation.mk'
    { toFun := g
      map_add' := fun a b => (algebraMap K L).injective (by simp [hg])
      map_smul' := fun c a => (algebraMap K L).injective (by
        simp [hg, Algebra.smul_def, Derivation.leibniz, hc]) }
    (fun a b => (algebraMap K L).injective (by simp [hg, Derivation.leibniz, smul_eq_mul]))
  have hD : D x = 1 := (algebraMap K L).injective (by simp [D, hg, w444354, w853243 hsep])
  have hex : ∃ d : Derivation F K K, d x = 1 := ⟨D, hD⟩
  have hdx : w093574 F x = D := by
    rw [w093574, dite_eq_left_of_eq_true (eq_true hex)]
    exact sub_eq_zero.1 (w813887 (hex.choose - D)
      (by rw [Derivation.coe_sub, Pi.sub_apply, hex.choose_spec, hD, sub_self]))
  rw [hdx]
  exact hg f

theorem w955069 {x z : K} (hx : Transcendental F x) (hz : Transcendental F z) {h : K} {n : ℕ} :
    h ∈ v124024 F k L x n ↔ h * w093574 F z x ^ n ∈ v124024 F k L z n := by
  have hxs := w798476 k L hx
  have hzs := w798476 k L hz
  set b := w093574 k (algebraMap K L z) (algebraMap K L x)
  have hab : b * w093574 k (algebraMap K L x) (algebraMap K L z) = 1 := by
    have := w534764 hzs hxs (algebraMap K L z)
    rw [w853243 hzs] at this
    exact this.symm
  have hb : b ≠ 0 := left_ne_zero_of_mul_eq_one hab
  rw [v067581, v067581, map_mul, map_pow, w567621 k L hz]
  rcases eq_or_ne (algebraMap K L h) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact iff_of_true (zero_mem _) (zero_mem _)
  have w872332 : b ^ n ≠ 0 := pow_ne_zero _ hb
  have e1 : w269440 k (b ^ n) = (n : ℤ) • w269440 k b := by rw [← zpow_natCast, w282975]
  have e2 : w269440 k b⁻¹ = -w269440 k b := by rw [← zpow_neg_one, w282975, neg_one_smul]
  unfold w943667
  rw [w756711 h0, w756711 (mul_ne_zero h0 w872332), w837436 h0 w872332, w101210 hxs hzs,
    eq_inv_of_mul_eq_one_right hab, e1, e2, smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero]

end w439130.w250134
