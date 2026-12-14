import P.M06486
import P.M51743
import P.M52566
import P.M39600

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D w357961.w560388.w846893
open w357961.w080701 (w702044)

section

def w255201 {F : Type} [Field F] [NumberField F] (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : ℝ :=
  1 + v152075 G + w351061.ht α + w351061.ht β + v088786 lam + Real.log |(discr F : ℝ)|

abbrev w569867 {F : Type} [Field F] [NumberField F] (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (w387038 F)[X] :=
  w452882.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev w200149 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (w702044 p)) (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (w387038 (w702044 p))[X] :=
  (w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w186276)

theorem w050614 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (w702044 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    w200149 σ G = G.map (MvPolynomial.map (w186276.comp σ)) := by
  rw [w200149, Polynomial.map_map]
  congr 1
  ext <;> simp

def w357832 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem w262859 :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (w357832 G H) =
        w357832 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => w403962.w662468 (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem w552000 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w158926 : w351061.ht (0 : F) = 0 := by
  simp [w351061.ht]

theorem w893037 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ v088786 P :=
  Finset.sum_nonneg fun _ _ => w552000 _

theorem w203215 (G : (w387038 F)[X]) : 0 ≤ v152075 G :=
  Finset.sum_nonneg fun _ _ => w893037 _

theorem w115692 (f : F[X]) : 0 ≤ v074802 f :=
  Finset.sum_nonneg fun _ _ => w552000 _

end

theorem w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def w618566 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def w800221 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * w618566 0 G + C (MvPolynomial.C β) * w618566 1 G +
    C lam * derivative G

private theorem w621807 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (w618566 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [w618566, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem w493635 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w603371 a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem w377905 (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem w791187 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (w800221 G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [w800221, coeff_add, coeff_C_mul, w621807, coeff_derivative]

theorem w201987 {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (w800221 G α β lam).map (MvPolynomial.map f) =
      w800221 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, w791187, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem w303007 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w603371 a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (w800221 G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [w493635 hG h, map_zero]
  simp [w791187, hp, w493635 hG (Nat.lt_succ_of_le hi)]

theorem w906552 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w603371 a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (w605702 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((w800221 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have w498175 := hG.w607557 i hi.le
    have hd := (w605702.mul ((hG.w607557 (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [w791187, w377905]
    rw [h1] at w498175
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (w351137 w498175 k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [w303007 hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem w337613 {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : w603371 a N G) (φ : R →+* K) :
    w042895 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.w607557 i hi).map φ

theorem w111506 {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (w387038 K)[X]}
    (hG : w042895 a N G) : w042895 a N (G.map (MvPolynomial.map f)) :=
  w337613 ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem w173215 {a N : ℕ} {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w603371
    a N w452882) :
    w042895 a N (w569867 w452882) :=
  w337613 hG _

end

section

theorem w032341 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : w603371 a N (G.map (MvPolynomial.map f))) : w603371 a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => w366945 hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.w607557 i hi

theorem w966492 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : w603371 a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.w607557 i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [w493635 hG hi]

end

section
variable {R : Type} [CommRing R]

theorem w631687 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : w603371
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, w697161 (hG.w607557 i hi) hm⟩
  · simp [w493635 hG hi] at hm

theorem w198534 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w603371 a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (w631687 hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem w970786 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, w377905]

theorem w710145 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : w603371 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [w970786]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.w607557 (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [w493635 hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w362897 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : w603371 a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [w970786, w493635 hG (Nat.lt_succ_of_le hi), mul_zero]

theorem w315522 (i : Fin 2) (G : (w387038 K)[X]) (n : ℕ) :
    (w269440 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  w621807 i G n

private theorem w520482 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) : w603371 a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem w560924 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    (v163401 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  w594378 hG (w710145 (w520482 hG)) fun i hi =>
    w362897 (w520482 hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem w450414 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G)
    (ha : 1 ≤ a) {lam : w387038 K} (w605702 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (v163401 G (w900527 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine w594378 hG
    (w906552 (w520482 hG) ha w605702 α β) fun i hi => ?_
  refine w303007 (w520482 hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem w253874 {a N : ℕ} {G : (w387038 K)[X]} {α β : K} {lam : w387038 K}
    (hD : v999155 a N G α β lam) : v163401 G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have w729679 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases w120671 : v163401 G (w900527 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [w120671]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(w450414 hD.form ha hD.w605702 α β).totalDegree w120671] at h
    omega

theorem w112984 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have w999028 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [w119904 (hG.hom i w999028), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel w999028], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def w899477 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem w135479 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    w899477 (G.map (MvPolynomial.map φ)) = (w899477 G).map (mapRingHom
        φ) := by
  rw [w899477, w899477, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem w901105 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    w112503 (w899477 G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [w112503, w899477, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem w400893 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w603371 a N G) (i : ℕ) : ((w899477 G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := w901105 G i j
  rw [w112503] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (w631687 hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem w234267 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w603371 a N G) : w290033 N (a * N) (w899477 G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (w400893 hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem w374725 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    (w897473.w295700 G).Monic ∧ (w897473.w295700 G).natDegree = N ∧ w290033 N (a * N)
        (w897473.w295700 G) ∧
      w476273 a (a * N : ℕ) (w897473.w295700 G) := by
  have w795580 : (w897473.w295700 G).natDegree = N :=
      by rw [w897473.w295700, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, w795580, w234267 (w520482 hG),
    fun i hi => ?_⟩
  have w999028 : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (w795580 ▸ h))
  have h1 := w400893 (w520482 hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel w999028]
  have h3 : ((w897473.w295700 G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem w766086 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (w263850 G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [w263850, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem w652689 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : w603371 a N G) : (w263850
        G).totalDegree ≤ a * N := by
  rw [w263850, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have w999028 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.w607557 i w999028).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le w999028
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end w403962.w897473
