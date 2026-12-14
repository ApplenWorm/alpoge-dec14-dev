module
public import P.M70841
public import P.M92735
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

@[expose] public section

noncomputable section

namespace w439130.w611278.v100749

open MvPolynomial w768258 w002521

variable {ι B : Type*} [CommRing B]

section Ring

variable [DecidableEq ι] [Fintype ι]

private def w990509 (J : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private def w856757 (J : Finset ι) : MvPolynomial ι B := monomial (w990509 J) 1

private theorem w114222 (J : Finset ι) (N : ℕ) :
    (w856757 J : MvPolynomial ι B) ^ N = monomial (N • w990509 J) 1 := by
  rw [w856757, monomial_pow, one_pow]

private theorem w772890 (J : Finset ι) (N : ℕ) :
    w663971 ι B (w856757 J ^ N) = AddMonoidAlgebra.single (w139058 J N) 1 := by
  rw [w114222, w106257]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [w277173, w990509, w139058, hi]

private theorem w192905 {J : Finset ι} {i : ι} (hi : i ∈ J) :
    X i ∣ (w856757 J : MvPolynomial ι B) :=
  X_dvd_monomial.2 (Or.inr (by simp [w990509, hi]))

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) (J : Finset ι)

private abbrev w984387 := Localization.Away (Ideal.Quotient.mk 𝔞 (X c))

private abbrev w457230 := Localization.Away
  (algebraMap (MvPolynomial ι B ⧸ 𝔞) (w984387 𝔞 c) (Ideal.Quotient.mk 𝔞 (w856757 J)))

private def w619642 : MvPolynomial ι B →ₐ[B] w457230 𝔞 c J :=
  (IsScalarTower.toAlgHom B (w984387 𝔞 c) (w457230 𝔞 c J)).comp
    ((IsScalarTower.toAlgHom B (MvPolynomial ι B ⧸ 𝔞) (w984387 𝔞 c)).comp
      (Ideal.Quotient.mkₐ B 𝔞))

private theorem w019616 (p : MvPolynomial ι B) :
    w619642 𝔞 c J p = algebraMap (w984387 𝔞 c) (w457230 𝔞 c J)
      (algebraMap (MvPolynomial ι B ⧸ 𝔞) (w984387 𝔞 c) (Ideal.Quotient.mk 𝔞 p)) :=
  rfl

variable {J} in
private theorem w502570 {i : ι} (hi : i ∈ J) : IsUnit (w619642 𝔞 c J (X i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ (w192905 hi)) ?_
  rw [w019616]
  exact IsLocalization.Away.algebraMap_isUnit _

private def w385392 (a : ι → ℤ) : w457230 𝔞 c J :=
  ∏ i, if h : i ∈ J then ↑((w502570 𝔞 c h).unit ^ a i)
    else w619642 𝔞 c J (X i) ^ (a i).toNat

private theorem w760065 : w385392 𝔞 c J 0 = 1 := by
  simp [w385392]

variable {J} in
private theorem w508896 {a b : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (hb : ∀ i ∉ J, 0 ≤ b i) :
    w385392 𝔞 c J (a + b) = w385392 𝔞 c J a * w385392 𝔞 c J b := by
  rw [w385392, w385392, w385392, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, zpow_add]
  · simp only [h, dite_false, Pi.add_apply, Int.toNat_add (ha i h) (hb i h), pow_add]

variable {J} in
private theorem w247379 {a : ι → ℤ} (ha : ∀ i ∉ J, a i = 0) :
    w385392 𝔞 c J (-a) * w385392 𝔞 c J a = 1 := by
  rw [← w508896 _ _ (fun i hi => by simp [ha i hi]) (fun i hi => (ha i hi).ge),
    neg_add_cancel, w760065]

private theorem w219052 (d : ι →₀ ℕ) :
    w385392 𝔞 c J (w277173 ι d) = w619642 𝔞 c J (monomial d 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    w385392]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, w277173]
  · simp [h, w277173]

private def w110800 : w529999 ι B →ₗ[B] w457230 𝔞 c J :=
  Finsupp.linearCombination B (w385392 𝔞 c J) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap

private theorem w166683 (f : w529999 ι B) :
    w110800 𝔞 c J f = f.coeff.sum fun a r => r • w385392 𝔞 c J a := by
  simp [w110800, Finsupp.linearCombination_apply]

private theorem w606009 (a : ι → ℤ) (r : B) :
    w110800 𝔞 c J (AddMonoidAlgebra.single a r) = r • w385392 𝔞 c J a := by
  simp [w110800]

variable {J} in
private theorem w334594 {f g : w529999 ι B} (hf : w964890 J f) (hg : w964890 J g) :
    w110800 𝔞 c J (f * g) = w110800 𝔞 c J f * w110800 𝔞 c J g := by
  rw [AddMonoidAlgebra.mul_def, map_finsuppSum, w166683, w166683,
    Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [w606009, w508896 _ _ (fun i hi => hf a ha i hi)
    (fun i hi => hg b hb i hi), smul_mul_smul_comm]

private theorem w836101 (p : MvPolynomial ι B) :
    w110800 𝔞 c J (w663971 ι B p) = w619642 𝔞 c J p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [w106257, w606009, w219052, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J} in
private theorem w597105 {a : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (p : MvPolynomial ι B) :
    w110800 𝔞 c J (AddMonoidAlgebra.single a 1 * w663971 ι B p) =
      w385392 𝔞 c J a * w619642 𝔞 c J p := by
  rw [w334594 _ _ (w692854 ha 1) (w656454 J p), w606009,
    one_smul, w836101]

end Ring

section w289150

variable [DecidableEq ι] [Fintype ι] (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) {J : Finset ι}

private theorem w649057 (hc : c ∈ J) {q : MvPolynomial ι B}
    (hq : w619642 𝔞 c J q = 0) : ∃ K : ℕ, w856757 J ^ K * q ∈ 𝔞 := by
  rw [w019616, IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap
    (MvPolynomial ι B ⧸ 𝔞) (w984387 𝔞 c) (Ideal.Quotient.mk 𝔞 (w856757 J))))] at hq
  obtain ⟨⟨_, hm⟩, w125084⟩ := hq
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  have hn : algebraMap (MvPolynomial ι B ⧸ 𝔞) (w984387 𝔞 c)
      (Ideal.Quotient.mk 𝔞 (w856757 J ^ n * q)) = 0 := by
    rwa [map_mul, map_pow, map_mul, map_pow]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk 𝔞 (X c)))] at hn
  obtain ⟨⟨_, hk⟩, w649193⟩ := hn
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hk
  have w491081 : X c ^ k * (w856757 J ^ n * q) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact w649193
  obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd (w192905 (B := B) hc) k
  refine ⟨k + n, ?_⟩
  have : w856757 J ^ (k + n) * q = t * (X c ^ k * (w856757 J ^ n * q)) := by
    rw [pow_add, ht]
    ring
  rw [this]
  exact 𝔞.mul_mem_left t w491081

private theorem w796227 (hc : c ∈ J) (y : w457230 𝔞 c J) :
    ∃ f, w964890 J f ∧ w110800 𝔞 c J f = y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap (MvPolynomial ι B ⧸ 𝔞)
    (w984387 𝔞 c) (Ideal.Quotient.mk 𝔞 (w856757 J))) y
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk 𝔞 (X c)) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  set b : ι →₀ ℕ := n • w990509 J + Finsupp.single c m
  have hb : ∀ i ∉ J, w277173 ι b i = 0 := fun i hi => by
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    simp [w277173, b, w990509, hi, hci]
  have w295639 : (monomial b 1 : MvPolynomial ι B) = w856757 J ^ n * X c ^ m := by
    rw [w114222, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hy : y * w619642 𝔞 c J (monomial b 1) = w619642 𝔞 c J q := by
    rw [w295639, map_mul, map_pow, map_pow, w019616, w019616, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hr, w019616]
  refine ⟨AddMonoidAlgebra.single (-w277173 ι b) 1 * w663971 ι B q,
    w796436 (fun i hi => by simp [hb i hi]) (w656454 J q), ?_⟩
  rw [w597105 _ _ (fun i hi => by simp [hb i hi]), ← hy,
    ← w219052, mul_left_comm, w247379 _ _ hb, mul_one]

end w289150

section Complex

variable [DecidableEq ι] [Fintype ι] (C : w768258 ι B) (J : Finset ι)

private def w680818 (n : ℕ) : Submodule B (Fin n → w529999 ι B) :=
  Submodule.pi Set.univ fun _ => w721017 J

omit [DecidableEq ι] [Fintype ι] in
private theorem w045930 {J : Finset ι} {n : ℕ} {v : Fin n → w529999 ι B} :
    v ∈ w680818 J n ↔ ∀ l, w964890 J (v l) := by
  simp [w680818, Submodule.mem_pi, w343144]

private abbrev w609526 :
    (Fin (C.rank 1) → w529999 ι B) →ₗ[B] (Fin (C.rank 0) → w529999 ι B) :=
  (Matrix.mulVecLin ((C.diff 0).map (w663971 ι B))).restrictScalars B

private abbrev w878880 :=
  w680818 J (C.rank 0) ⧸ (Submodule.map (w609526 C) (w680818 J (C.rank 1))).comap
    (w680818 J (C.rank 0)).subtype

omit [DecidableEq ι] [Fintype ι] in
private theorem w204432 (s : w529999 ι B)
    (p : Fin (C.rank 1) → MvPolynomial ι B) :
    w609526 C (s • (w663971 ι B ∘ p)) = s • (w663971 ι B ∘ (C.diff 0).mulVec p) := by
  funext k
  simp [RingHom.map_mulVec]

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι)

private abbrev w988085 :
    (Fin (C.rank 0) → w529999 ι B) →ₗ[B] (Fin (C.rank 0) → w457230 𝔞 c J) :=
  LinearMap.compLeft (w110800 𝔞 c J) _

variable {C J 𝔞 c}

private theorem w040875
    (w102701 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {w : Fin (C.rank 1) → w529999 ι B} (hw : ∀ l, w964890 J (w l)) :
    w988085 C J 𝔞 c (w609526 C w) = 0 := by
  obtain ⟨N, p, rfl⟩ := w862481 w hw
  have hmem := (w102701 _).1 ⟨p, rfl⟩
  funext k
  rw [w204432]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [w597105 _ _ (w126569 _), w019616,
    Ideal.Quotient.eq_zero_iff_mem.2 (hmem k), map_zero, map_zero, mul_zero]

private theorem w478138 (hc : c ∈ J)
    (w102701 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {v : Fin (C.rank 0) → w529999 ι B} (w573381 : ∀ k, w964890 J (v k))
    (h0 : w988085 C J 𝔞 c v = 0) : ∃ w, (∀ l, w964890 J (w l)) ∧ w609526 C w = v := by
  obtain ⟨N, p, rfl⟩ := w862481 v w573381
  have hp : ∀ k, w619642 𝔞 c J (p k) = 0 := fun k => by
    have h := congrFun h0 k
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [w597105 _ _ (w126569 _)] at h
    have hu := w247379 𝔞 c (J := J) (a := w139058 J N)
      (fun i hi => by simp [w139058, hi])
    calc w619642 𝔞 c J (p k)
        = w385392 𝔞 c J (w139058 J N) *
          (w385392 𝔞 c J (-w139058 J N) * w619642 𝔞 c J (p k)) := by
          rw [← mul_assoc, mul_comm (w385392 _ _ _ (w139058 J N)), hu, one_mul]
      _ = 0 := by rw [h, mul_zero]
  choose K hK using fun k => w649057 𝔞 c hc (hp k)
  set K' := ∑ k, K k
  have hK' : ∀ k, ((w856757 J : MvPolynomial ι B) ^ K' • p) k ∈ 𝔞 := fun k => by
    have hle : K k ≤ K' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact 𝔞.mul_mem_left _ (hK k)
  obtain ⟨u, hu⟩ := (w102701 _).2 hK'
  refine ⟨AddMonoidAlgebra.single (-w139058 J ↑(N + K')) (1 : B) • (w663971 ι B ∘ u),
    fun l => w796436 (w126569 _) (w656454 J _), ?_⟩
  have he : -w139058 J ↑(N + K') + w139058 J ↑K' = -w139058 J N := by
    funext i
    simp only [w139058, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast; ring
  rw [w204432, hu]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul,
    w772890, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, he]

private def w708965
    (w102701 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    w878880 C J →ₗ[B] (Fin (C.rank 0) → w457230 𝔞 c J) :=
  Submodule.liftQ _ (w988085 C J 𝔞 c ∘ₗ (w680818 J (C.rank 0)).subtype) (by
    rintro ⟨v, w573381⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change w609526 C w = v at hwv
    rw [LinearMap.mem_ker]
    change w988085 C J 𝔞 c v = 0
    rw [← hwv]
    exact w040875 w102701 (w045930.1 hw))

private theorem w944715 (hc : c ∈ J)
    (w102701 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    Function.Bijective (w708965 (J := J) (c := c) w102701) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun y => ?_⟩
  · rintro ⟨v, w573381⟩ h0
    obtain ⟨w, hw, hwv⟩ :=
      w478138 hc w102701 (w045930.1 w573381) (LinearMap.mem_ker.1 h0)
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w, w045930.2 hw, hwv⟩)
  · choose f hf using fun k => w796227 𝔞 c hc (y k)
    refine ⟨Submodule.Quotient.mk ⟨f, w045930.2 fun k => (hf k).1⟩, ?_⟩
    funext k
    exact (hf k).2

omit [DecidableEq ι] [Fintype ι] in
private theorem w458123 [Finite ι] (hc : c ∈ J)
    (w102701 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    [Module.Flat B (w984387 𝔞 c)] : Module.Flat B (w878880 C J) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Flat B (Fin (C.rank 0) → w457230 𝔞 c J) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype B (Fin (C.rank 0)) fun _ => w457230 𝔞 c J).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (w944715 hc w102701))

end Complex

section Retract

variable [Fintype ι] (C : w768258 ι B) (J : Finset ι) (d : ℤ)

private def w048484 (k : ℕ) :
    (Fin (C.rank k) → w529999 ι B) →ₗ[B] (Fin (C.rank k) → w529999 ι B) :=
  LinearMap.pi fun l => w717651 (d - C.twist k l) ∘ₗ LinearMap.proj l

private theorem w203933 {k : ℕ} {v : Fin (C.rank k) → w529999 ι B}
    (w573381 : ∀ l, w964890 J (v l)) : w048484 C d k v ∈ C.w078197 k J d :=
  fun l => ⟨w733329 _ (w573381 l), w584672.2 (w289990 _ _)⟩

private theorem w475606 {k : ℕ} {v : Fin (C.rank k) → w529999 ι B}
    (w573381 : v ∈ C.w078197 k J d) : w048484 C d k v = v :=
  funext fun l => w637954 (w584672.1 (w573381 l).2)

private theorem w170840 (k : ℕ) :
    C.w078197 k J d ≤ w680818 J (C.rank k) :=
  fun _ w573381 => w045930.2 fun l => (w573381 l).1

private theorem w419054 (w : Fin (C.rank 1) → w529999 ι B) :
    w048484 C d 0 (w609526 C w) = w609526 C (w048484 C d 1 w) := by
  funext k
  simp only [w048484, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : C.diff 0 k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := C.homogeneous 0 k l h
  have h1 : C.twist (0 + 1) l = C.twist 1 l := rfl
  have h2 : d - C.twist 0 k = n + (d - C.twist 1 l) := by omega
  rw [h2, w786915 _ (w969036 hh)]

private def w248151 : C.w717844 J d →ₗ[B] w878880 C J :=
  Submodule.mapQ _ _ (Submodule.inclusion (w170840 C J d 0)) (by
    rintro ⟨v, w573381⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2
      (Submodule.mem_map.2 ⟨w, w170840 C J d 1 hw, hwv⟩)))

private def w911612 : w878880 C J →ₗ[B] C.w717844 J d :=
  Submodule.mapQ _ _ ((w048484 C d 0 ∘ₗ (w680818 J (C.rank 0)).subtype).codRestrict
    (C.w078197 0 J d) fun v => w203933 C J d (w045930.1 v.2)) (by
    rintro ⟨v, w573381⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change w609526 C w = v at hwv
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨w048484 C d 1 w, w203933 C J d (w045930.1 hw), ?_⟩))
    rw [← w419054, hwv]
    rfl)

private theorem w649959 :
    w911612 C J d ∘ₗ w248151 C J d = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  exact congrArg _ (Subtype.ext (w475606 C J d v.2))

end Retract

theorem w486228 : w176706 := by
  intro ι B _ _ C 𝔞 _ w102701 w947021 J w513829 d
  classical
  obtain ⟨c, hc⟩ := w513829
  have := w947021 c
  have := w458123 hc w102701 (C := C) (𝔞 := 𝔞)
  exact Module.Flat.of_retract (w248151 C J d) (w911612 C J d)
    (w649959 C J d)

end w439130.w611278.v100749
