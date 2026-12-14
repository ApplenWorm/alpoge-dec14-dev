module
public import P.M65051
public import P.M82606
public import P.M90347
public import P.M29282

@[expose] public section

namespace w439130.v262029.v131027

open w387988 UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm

namespace w189717

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem w155157 (g h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    w849359 ρ (g * h) φ = w849359 ρ g (w849359 ρ h φ) := by
  funext x
  simp only [w849359, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem w974835 (φ : (Fin 3 → ZMod p) → ℂ) : w849359 ρ 1 φ = φ := by
  funext x
  simp only [w849359, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem w105753 {ι : Type*} (g : SL(2, ZMod p)) (s : Finset ι)
    (φ : ι → (Fin 3 → ZMod p) → ℂ) : w849359 ρ g (∑ i ∈ s, φ i) = ∑ i ∈ s, w849359 ρ g (φ i) := by
  funext x
  simp only [w849359, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem w917472 (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) :
    w849359 ρ g (fun y => φ y * c) = fun x => w849359 ρ g φ x * c := by
  funext x
  simp only [w849359, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

noncomputable def v137121 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) :
    ((Fin 3 → ZMod p) → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∑ x, l x * w754698 ρ R (w849359 ρ h φ) x
  map_add' φ ψ := by
    simp only [w754698, w849359, Finset.sum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [w754698, w849359, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

noncomputable def w332970 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (z : Fin 3 → ZMod p) : ℂ :=
  v137121 ρ l R h fun w => if z = w then 1 else 0

theorem w196658 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : v137121 ρ l R h φ = ∑ z, w332970 ρ l R h z * φ z := by
  rw [LinearMap.pi_apply_eq_sum_univ (v137121 ρ l R h) φ]
  exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul, mul_comm]; rfl

theorem w983557 (A : Subring ℂ) (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (hl : ∀ x, l x ∈ A) (hρ : ∀ g x y, ρ g x y ∈ A) (z : Fin 3 → ZMod p) :
    w332970 ρ l R h z ∈ A := by
  simp only [w332970, v137121, LinearMap.coe_mk, AddHom.coe_mk, w754698, w849359,
    Finset.sum_apply]
  refine A.sum_mem fun x _ => A.mul_mem (hl x) (A.sum_mem fun g _ => A.sum_mem fun y _ =>
    A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) (A.sum_mem fun w _ =>
      A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) ?_))
  split_ifs
  exacts [A.one_mem, A.zero_mem]

def w813077 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (h⁻¹).1 * J * h.1

theorem w713715 (h : SL(2, ZMod p)) : h.1 * (h⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel h)

theorem w166511 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) :
    w813077 (w813077 J h) h⁻¹ = J := by
  simp only [w813077, inv_inv]
  calc h.1 * ((h⁻¹).1 * J * h.1) * (h⁻¹).1 = (h.1 * (h⁻¹).1) * J * (h.1 * (h⁻¹).1) := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [w713715, Matrix.one_mul, Matrix.mul_one]

theorem w560133 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (h : SL(2, ZMod p)) (hg : g ∈ w808351 J) :
    h⁻¹ * g * h ∈ w808351 (w813077 J h) := by
  simp only [w808351, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  have w456038 : (h⁻¹ * g * h).1 * w813077 J h = (h⁻¹).1 * (g.1 * J) * h.1 := by
    change (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1) = _
    calc (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1)
        = (h⁻¹).1 * g.1 * (h.1 * (h⁻¹).1) * J * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [w713715, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have w475049 : w813077 J h * (h⁻¹ * g * h).1 = (h⁻¹).1 * (J * g.1) * h.1 := by
    change (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1) = _
    calc (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1)
        = (h⁻¹).1 * J * (h.1 * (h⁻¹).1) * g.1 * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [w713715, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rcases hg with hg | hg
  · exact Or.inl (by rw [w456038, w475049, hg])
  · exact Or.inr (by rw [w456038, w475049, hg, Matrix.mul_neg, Matrix.neg_mul])

theorem w992036 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ w808351 J) : -g ∈ w808351 J := by
  simp only [w808351, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  change (-g.1) * J = J * (-g.1) ∨ (-g.1) * J = -(J * (-g.1))
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_inj, neg_neg, neg_eq_iff_eq_neg]
  exact hg

theorem w427514 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : w567304 J R) (h : SL(2, ZMod p)) :
    w567304 (w813077 J h) (R.image fun g => h⁻¹ * g * h) := by
  refine ⟨fun g' hg' => ?_, fun g' hg' => ?_, fun g' hg' hneg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact w560133 h (hR.1 hg)
  · have hc := w560133 h⁻¹ hg'
    rw [w166511, inv_inv] at hc
    rcases hR.2.1 _ hc with h1 | h1
    · exact Or.inl (Finset.mem_image.2 ⟨_, h1, by group⟩)
    · refine Or.inr (Finset.mem_image.2 ⟨_, h1, ?_⟩)
      simp only [mul_neg, neg_mul, neg_inj]
      group
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    obtain ⟨g₂, hg₂, e⟩ := Finset.mem_image.1 hneg
    have : g₂ = -g := by
      have e' := congrArg (fun x => h * x * h⁻¹) e
      simp only [mul_neg, neg_mul] at e'
      simpa [mul_assoc] using e'
    exact hR.2.2 g hg (this ▸ hg₂)

theorem w436216 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) (h : SL(2, ZMod p)) :
    w903213 (w813077 J h) := by
  have ht : (w813077 J h).trace = J.trace := by
    rw [w813077, Matrix.trace_mul_cycle, w713715, Matrix.one_mul]
  have hd : (w813077 J h).det = J.det := by
    rw [w813077, Matrix.det_mul, Matrix.det_mul, h.2, (h⁻¹).2, one_mul, mul_one]
  exact ⟨ht ▸ w513829.1, fun a => hd ▸ w513829.2 a⟩

theorem w016733 (hp : 2 < p) (g : SL(2, ZMod p)) : g ≠ -g := by
  intro hg
  have h1 : (1 : SL(2, ZMod p)) = -1 := by
    calc (1 : SL(2, ZMod p)) = g⁻¹ * g := (inv_mul_cancel g).symm
      _ = g⁻¹ * -g := by rw [← hg]
      _ = -1 := by rw [mul_neg, inv_mul_cancel]
  have w783849 := congrArg (fun x : SL(2, ZMod p) => x.1 0 0) h1
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0)
    at w783849
  simp only [Matrix.one_apply_eq] at w783849
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination w783849
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
theorem w168044 (hp : 2 < p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ R, w567304 J R := by
  classical
  let e := Fintype.equivFin SL(2, ZMod p)
  refine ⟨(w808351 J).filter fun g => e g < e (-g), Finset.filter_subset _ _,
    fun g hg => ?_, fun g hg hg' => ?_⟩
  · have w713276 : e g ≠ e (-g) := fun h => w016733 hp g (e.injective h)
    rcases lt_or_gt_of_ne w713276 with hlt | hlt
    · exact Or.inl (Finset.mem_filter.2 ⟨hg, hlt⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨w992036 hg, by rwa [neg_neg]⟩)
  · have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    rw [neg_neg] at h2
    exact lt_asymm h1 h2

theorem w262546 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : w567304 J R) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : w849359 ρ (-1) φ = φ) :
    w242384 ρ J φ = w754698 ρ R φ + w754698 ρ R φ := by
  classical
  have hN : w808351 J = R ∪ R.image fun g => -g := by
    ext g
    simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨fun hg => ?_, ?_⟩
    · rcases hR.2.1 g hg with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨-g, h1, neg_neg g⟩
    · rintro (h1 | ⟨g', h1, rfl⟩)
      · exact hR.1 h1
      · exact w992036 (hR.1 h1)
  have hd : Disjoint R (R.image fun g => -g) := by
    rw [Finset.disjoint_left]
    rintro g hg hg'
    obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 hg'
    exact hR.2.2 g' h1 hg
  rw [w242384, hN, Finset.sum_union hd, Finset.sum_image fun a _ b _ h => neg_injective h]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_neg_one, w155157, hφ]

theorem w736129 (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    w754698 ρ R (w849359 ρ h φ) = w849359 ρ h (w754698 ρ (R.image fun g => h⁻¹ * g * h) φ) := by
  classical
  rw [w754698, w754698, w105753, Finset.sum_image fun a _ b _ e => by simpa using e]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← w155157, ← w155157]
  congr 1
  group

section Integral

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ} (w573381 : IsNonarchimedean v)

theorem w853505 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ w188075.v942309 w573381 := by
  refine ⟨⟨_, hζ⟩, rfl, le_of_eq ?_⟩
  have w462571 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hL : (⟨_, hζ⟩ : L) ^ p = 1 := Subtype.ext (by simpa using w462571)
  have hv1 : v ⟨_, hζ⟩ ^ p = 1 := by rw [← map_pow, hL, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 hv1

theorem w706851 (hW : w106290 ρ) (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L)
    (w710571 : ∀ a : L, (a : ℂ) = p → v a = 1) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ρ g x y ∈ w188075.v942309 w573381 := by
  have hc : w012249 p ≤ w188075.v942309 w573381 :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 (w853505 w573381 hζ))
  obtain ⟨a, ha, hav⟩ := hc (hW.2.1 g x y)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : v (p : L) = 1 := w710571 _ (by simp)
  refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
  · push_cast
    rw [ha]
    field_simp
  · rw [map_div₀, map_pow, hp1, one_pow, div_one]
    exact hav

end Integral

def w571448 (A : Subring ℂ) : Subring (PowerSeries ℂ) where
  carrier := {P | ∀ i, P.coeff i ∈ A}
  mul_mem' {P Q} hP hQ i := by
    rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun x _ => A.mul_mem (hP _) (hQ _)
  one_mem' i := by
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  add_mem' {P Q} hP hQ i := by
    rw [map_add]
    exact A.add_mem (hP i) (hQ i)
  zero_mem' i := by
    rw [map_zero]
    exact A.zero_mem
  neg_mem' {P} hP i := by
    rw [map_neg]
    exact A.neg_mem (hP i)

theorem w847688 (A : Subring ℂ) {X : Type*} [Fintype X] (c : X → ℂ) (P : X → PowerSeries ℂ)
    (hc : ∀ z, c z ∈ A) (hP : ∀ z i, (P z).coeff i ∈ A) (n i : ℕ) :
    ((∑ z, c z • P z) ^ n).coeff i ∈ A := by
  have hmem : (∑ z, c z • P z) ∈ w571448 A := by
    refine (w571448 A).sum_mem fun z _ j => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    exact A.mul_mem (hc z) (hP z j)
  exact (w571448 A).pow_mem hmem n i

theorem w353379 (P : PowerSeries ℂ) (r n : ℕ) (hP : ∀ i < r, P.coeff i = 0) :
    (P ^ n).coeff (n * r) = P.coeff r ^ n ∧ ∀ i < n * r, (P ^ n).coeff i = 0 := by
  obtain ⟨Q, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hP
  have hQ : (PowerSeries.X ^ r * Q).coeff r = Q.coeff 0 := by
    simp [PowerSeries.coeff_X_pow_mul']
  rw [hQ, mul_pow, ← pow_mul, mul_comm r n]
  refine ⟨?_, fun i hi => ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ n * r ≤ i by omega]

theorem w483954 {X : Type*} [Fintype X] (k : ℤ) (γ : SL(2, ℤ)) (c : X → ℂ) (F : X → ℍ → ℂ) :
    (fun τ => ∑ z, c z * F z τ) ∣[k] γ = fun τ => ∑ z, c z * (F z ∣[k] γ) τ := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul, mul_assoc]

theorem w639555 (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    (F ^ n) ∣[(n : ℤ) * k] γ = (F ∣[k] γ) ^ n := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (denom γ τ ^ (-k)), ← _root_.zpow_mul]
  ring_nf

theorem w059056 (k : ℤ) (hk : Even k) (F : ℍ → ℂ) : F ∣[k] (-1 : SL(2, ℤ)) = F := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have h1 : (-1 : SL(2, ℤ)) • τ = τ := by rw [ModularGroup.SL_neg_smul, one_smul]
  have h2 : denom (-1 : SL(2, ℤ)) τ = -1 := by simp [denom]
  rw [h1, h2, hk.neg.neg_one_zpow, mul_one]

theorem w045939 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : v137121 ρ l R 1 (w849359 ρ h φ) = v137121 ρ l R h φ := by
  simp only [v137121, LinearMap.coe_mk, AddHom.coe_mk, w974835]

omit [Fact p.Prime] in
theorem w005447 : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem w244052 {k : ℤ} {X : Type*} [Fintype X] (f : X → ModularForm (Gamma p) k)
    (c : X → ℂ) : qExpansion p ⇑(∑ z, c z • f z) = ∑ z, c z • qExpansion p (f z) := by
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← ModularForm.qExpansionAddHom_apply hh w005447, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
    ModularForm.qExpansion_smul hh w005447]

end w189717

open w189717 in
theorem w861011 : w189717 := by
  intro w171548 w263329 w623020 w055875 w239323 w576623 p n s k _ κ ρ J F _ _ φ j τ w hp hT hS hW w513829 hj hw hwp hsum
  have w796932 : 20 ≤ p := by
    have h := w387988.w890344.w529221 hp
    have w739633 : (20 : ℝ) ≤ p := le_trans (by norm_num) h
    exact_mod_cast w739633
  have hp2 : 2 < p := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [⟨1, rfl⟩, ⟨5, rfl⟩]
  have w772051 := w171548 p n s (2 * m) κ ρ w796932 hT hS hW
  have hfix : ∀ τ', w849359 ρ (-1) (w349535 κ s τ') = w349535 κ s τ' := by
    intro τ'
    funext x
    have h := w772051.1 (-1 : SL(2, ℤ)) τ' x
    rw [w059056 _ ⟨(m : ℤ), by push_cast; ring⟩] at h
    have w428092 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
      ext i j
      simp
    rw [w428092] at h
    exact h.symm
  obtain ⟨R, hR⟩ := w168044 hp2 J
  have w117673 : ∀ x, w754698 ρ R (w349535 κ s τ) x = 0 := by
    intro x
    have h1 := congrFun (w262546 ρ hR _ (hfix τ)) x
    have h2 : w242384 ρ J (w349535 κ s τ) x = 0 := by
      have e : w349535 (p := p) κ s τ = fun y => w453003 κ τ y * ModularForm.eta τ ^ s := rfl
      have h3 := congrFun hsum x
      simp only [w242384, Finset.sum_apply, Pi.zero_apply] at h3
      rw [e, w242384, Finset.sum_apply]
      simp only [w917472, ← Finset.sum_mul, h3, zero_mul]
    rw [h2, Pi.add_apply] at h1
    linear_combination -h1 / 2
  obtain ⟨L, v, w573381, w330347, hζ, w173450, w710571, S, w279961, w892760⟩ := w239323 F φ j w p (p ^ 7) hwp hw
  have w574023 := w706851 ρ w573381 hW hζ w710571
  have w833823 := fun h : SL(2, ZMod p) =>
    w055875 p n s (2 * m) κ ρ (w813077 J h) (R.image fun g => h⁻¹ * g * h) h L v hp hT hS hW
      (w436216 w513829 h).1 (w870227 (w436216 w513829 h)).1
      (w870227 (w436216 w513829 h)).2
      (w427514 hR h) w573381 hζ w710571
  choose w977210 w625572 using fun h x => (w833823 h).1 x
  have w883983 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          Fintype.card_le_of_injective _ Subtype.val_injective
      _ = p ^ 4 := by
          change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          ring
  obtain ⟨l, w239942, w898940⟩ := w576623 L v (Fin 3 → ZMod p) (Finset.univ.image w977210) w573381
    (fun u hu x => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      exact (w625572 h x).2)
    (fun u hu => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨x, a, ha, hva⟩ := (w833823 h).2
      exact ⟨x, by rwa [show w977210 h x = a from Subtype.ext ((w625572 h x).1.trans ha.symm)]⟩)
    ⟨S, lt_of_le_of_lt (by
      calc (Finset.univ.image w977210).card * Fintype.card (Fin 3 → ZMod p)
          ≤ p ^ 4 * p ^ 3 := Nat.mul_le_mul (Finset.card_image_le.trans w883983) (by simp [ZMod.card])
        _ = p ^ 7 := by ring) w279961, w892760⟩
  choose f hf1 hf2 w698407 w998493 using w263329 p n s (2 * m) κ ρ w796932 hT hS hW
  set w013515 : (Fin 3 → ZMod p) → ℂ := fun x => (l x : ℂ) with w448414
  have w403622 : ∀ x, w013515 x ∈ w188075.v942309 w573381 := fun x => ⟨l x, rfl, w239942 x⟩
  let V : SL(2, ZMod p) → ModularForm (Gamma p) ((2 * m : ℕ) : ℤ) :=
    fun h => ∑ z, w332970 ρ w013515 R h z • f z
  have w415857 : ∀ h τ', V h τ' = v137121 ρ w013515 R h (w349535 κ s τ') := by
    intro h τ'
    rw [w196658]
    simp [V, hf1]
  have w267011 : ∀ γ : SL(2, ℤ), ⇑(V 1) ∣[((2 * m : ℕ) : ℤ)] γ =
      ⇑(V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)) := by
    intro γ
    have e1 : ⇑(V 1) = fun τ' => ∑ z, w332970 ρ w013515 R 1 z * (fun τ'' => w349535 κ s τ'' z) τ' := by
      funext τ'
      simp [V, hf1]
    rw [e1, w483954]
    funext τ'
    rw [w415857]
    simp only [w772051.1 γ τ']
    rw [← w196658, w045939]
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w596092 : ((6 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) = ((12 * m : ℕ) : ℤ) := by push_cast; ring
  let G : ModularForm (Gamma p) ((12 * m : ℕ) : ℤ) := ModularForm.mcast w596092 ((V 1).pow 6)
  have w659517 : ⇑G = ⇑(V 1) ^ 6 := ModularForm.coe_pow (V 1) 6
  have hG : ∀ γ : SL(2, ℤ), ⇑G ∣[((12 * m : ℕ) : ℤ)] γ =
      ⇑((V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)).pow 6) := by
    intro γ
    rw [w659517, ← w596092, w639555, w267011, ModularForm.coe_pow]
  have w074307 : ∀ γ : SL(2, ℤ), qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ) =
      (∑ z, w332970 ρ w013515 R (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z •
        qExpansion p (f z)) ^ 6 := by
    intro γ
    rw [hG, ModularForm.qExpansion_pow hh w005447, w244052]
  have hfA : ∀ z i, (qExpansion p (f z)).coeff i ∈ w188075.v942309 w573381 := by
    intro z i
    obtain ⟨a, ha⟩ := hf2 z i
    rw [ha]
    exact intCast_mem _ a
  have hint : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1 := by
    intro γ i
    rw [w074307]
    obtain ⟨a, ha, hva⟩ := w847688 _ _ _
      (w983557 ρ _ w013515 R _ w403622 w574023) hfA 6 i
    exact ⟨a, ha.symm, hva⟩
  have hlead : ∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
      ∀ i < r, (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    rw [w074307]
    set h := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
    set P := ∑ z, w332970 ρ w013515 R h z • qExpansion p (f z) with hP
    have w918288 : ∀ i, P.coeff i = ∑ z, w332970 ρ w013515 R h z * (qExpansion p (f z)).coeff i := by
      intro i
      simp [P, map_sum]
    have hP0 : ∀ i < (n + s * p) / 24, P.coeff i = 0 := fun i hi => by
      rw [w918288]
      simp [w698407 _ _ hi]
    have w895930 : P.coeff ((n + s * p) / 24) = ((∑ x, l x * w977210 h x : L) : ℂ) := by
      rw [w918288]
      simp only [w998493]
      change ∑ z, w332970 ρ w013515 R h z * w267104 n κ z = _
      rw [← w196658]
      simp only [v137121, LinearMap.coe_mk, AddHom.coe_mk, w736129]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(w625572 h x).1]
    obtain ⟨w911673, w800715⟩ := w353379 P _ 6 hP0
    have hunit : v (∑ x, l x * w977210 h x) = 1 := w898940 _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))
    refine ⟨6 * ((n + s * p) / 24), (∑ x, l x * w977210 h x) ^ 6, by rw [map_pow, hunit, one_pow],
      ?_, w800715⟩
    rw [w911673, w895930]
    push_cast
    rfl
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ModularForm.discriminant τ)⁻¹ (by norm_num : 0 < 12)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hμ
    exact hΔ (inv_eq_zero.1 hμ.symm)
  have w713276 := (w623020 p m G L v τ μ ⟨φ j, w330347 j⟩ 1 (by omega) w573381 hμ0 (by
      change φ j = μ ^ 12 * ModularForm.E₄ τ ^ 3
      rw [hμ, ← hj]
      field_simp) (by
      rw [hμ]
      simp [hΔ]) hint).2 (by
      rw [map_one]
      exact w173450 _ rfl) hlead
  apply w713276
  have e1 : G τ = (V 1 τ) ^ 6 := by
    rw [w659517]
    rfl
  rw [e1, w415857]
  simp [v137121, w974835, w117673]

end w439130.v262029.v131027
