module
public import P.M00354

@[expose] public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open MvPolynomial w768258

variable {ι B : Type*} [CommRing B]

private def w842644 [DecidableEq ι] (J : Finset ι) (z : ℤ) : w529999 ι B :=
  AddMonoidAlgebra.single (fun i => if i ∈ J then z else 0) 1

private theorem w215976 [DecidableEq ι] (J : Finset ι) (a b : ℤ) :
    (w842644 J a : w529999 ι B) * w842644 J b = w842644 J (a + b) := by
  rw [w842644, w842644, AddMonoidAlgebra.single_mul_single, mul_one, w842644]
  congr 1
  funext i
  split_ifs <;> simp_all

private theorem w556935 [DecidableEq ι] (J : Finset ι) :
    (w842644 J 0 : w529999 ι B) = 1 := by
  rw [w842644, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  simp

private theorem w591281 [DecidableEq ι] (z : ℤ) :
    (w842644 ∅ z : w529999 ι B) = 1 := by
  rw [w842644, AddMonoidAlgebra.one_def]
  congr 1

private theorem w998119 [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (g : w529999 ι B) : w842644 J (-z) * (w842644 J z * g) = g := by
  rw [← mul_assoc, w215976, neg_add_cancel, w556935, one_mul]

private theorem w018182 [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J)
    (z : ℤ) : (w842644 J z : w529999 ι B) = w842644 {j} z * w842644 (J.erase j) z := by
  rw [w842644, w842644, w842644, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [h]

private theorem w195655 [DecidableEq ι] (i : ι) (n : ℕ) :
    w663971 ι B (X i ^ n) = w842644 {i} n := by
  rw [map_pow, w842644]
  simp only [w663971, X, AddMonoidAlgebra.mapDomainRingHom_apply]
  erw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow]
  congr 1
  · funext k
    by_cases h : k = i <;> simp [w277173, h]
  · simp

private theorem w235775 [DecidableEq ι] (J : Finset ι) (n : ℕ) :
    w663971 ι B (∏ i ∈ J, X i ^ n) = w842644 J n := by
  induction J using Finset.induction_on with
  | empty => simp [w591281]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, w195655,
      w018182 (Finset.mem_insert_self a s), Finset.erase_insert ha]

private theorem w140979 : Function.Injective (w277173 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [w277173] using congrFun h i

private theorem w646340 : Function.Injective (w663971 ι B) :=
  AddMonoidAlgebra.mapDomain_injective w140979

private theorem w457740 (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (w663971 ι B p).coeff (w277173 ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective w140979 _ _

private theorem w598955 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (w663971 ι B p).coeff.support) :
    ∃ d ∈ p.support, w277173 ι d = a := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support ha)

private theorem w318976 [Finite ι] (f : w529999 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, w663971 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ w140979 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [w277173, hf a ha i]

private theorem w136230 {b a : ι → ℤ} {f : w529999 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

private theorem w566693 [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (p : MvPolynomial ι B) : w964890 J (w842644 J z * w663971 ι B p) := fun a ha i hi => by
  obtain ⟨d, -, hd⟩ := w598955 (w136230 ha)
  have := congrFun hd i
  simp only [w277173, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, hi,
    ↓reduceIte, neg_zero, zero_add] at this
  omega

private theorem w676301 [Fintype ι] [DecidableEq ι] {d : ℤ}
    {g : w529999 ι B} (hg : w257541 d g) (J : Finset ι) (z : ℤ) :
    w257541 (d + z * J.card) (w842644 J z * g) := fun a ha => by
  have := hg _ (w136230 ha)
  have hs : ∑ i, (if i ∈ J then z else 0) = z * J.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
  linarith

private theorem w374513 [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) : w257541 n (w663971 ι B p) := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := w598955 ha
  have h := hp (Finsupp.mem_support_iff.1 hd)
  change Finsupp.weight (fun _ => 1) d = n at h
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
  simp only [w277173, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast h

private theorem w181080 [Fintype ι] {p : MvPolynomial ι B}
    {n : ℕ} (h : w257541 n (w663971 ι B p)) : p ∈ homogeneousSubmodule ι B n := by
  rw [mem_homogeneousSubmodule]
  intro d hd
  have h' := h _ (by rwa [Finsupp.mem_support_iff, w457740])
  change Finsupp.weight (fun _ => 1) d = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [w277173, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  exact_mod_cast h'

private theorem w444592 [Finite ι] [DecidableEq ι] {K : Finset ι}
    {g : w529999 ι B} (hg : w964890 K g) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ r, w663971 ι B r = w842644 K n * g := by
  have := Fintype.ofFinite ι
  refine ⟨g.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat,
    fun n hn => w318976 _ fun a ha i => ?_⟩
  have ha' := w136230 ha
  have h1 := (Finset.le_sup
    (f := fun i => (-(-(fun i => if i ∈ K then (n : ℤ) else 0) + a) i).toNat)
    (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha')
  by_cases hi : i ∈ K
  · simp only [Pi.add_apply, Pi.neg_apply, hi, ↓reduceIte] at h1
    omega
  · have := hg _ ha' i hi
    simpa [hi] using this

private theorem w303138 {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℕ) (a : α) (b : β) :
    F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private theorem w114880 [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (I : Finset ι)
    (n : ℕ) (v : MvPolynomial ι B ⧸ 𝔞) :
    (w540970 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) I ^ n) v =
      Ideal.Quotient.mk 𝔞 (∏ i ∈ I, X i ^ n) * v := by
  have hlist : ∀ l : List ι,
      (l.map fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (l.map X).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one]; rfl
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  have w078566 : ((I.sort (· ≤ ·)).map X).prod = ∏ i ∈ I, (X i : MvPolynomial ι B) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe]
  rw [w540970, hlist, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, w078566,
    Finset.prod_pow]

private theorem w660465 [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (N : ℕ)
    (r : Finset ι → MvPolynomial ι B) (J : Finset ι) :
    w587209 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N
        (fun K => Ideal.Quotient.mk 𝔞 (r K)) J =
      Ideal.Quotient.mk 𝔞
        (∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * r (J.erase j))) := by
  simp [w587209, LinearMap.pow_mulLeft, map_sum]

private theorem w215906 [LinearOrder ι] (g : Finset ι → w529999 ι B)
    (J : Finset ι) (z : ℤ) :
    w842644 J z * w103277 g J = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
      (w842644 {j} z * (w842644 (J.erase j) z * g (J.erase j))) := by
  rw [w103277, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, w018182 hj, mul_assoc]

theorem w023331 : w338050.{u} := by
  intro ι B _ _ _ C 𝔞 hrank w421934 hpres q m hex N c hc w812574
  set L := w663971 ι B
  set k₀ : Fin (C.rank 0) := ⟨0, by omega⟩
  have hlift : ∀ I : Finset ι, ∃ p : MvPolynomial ι B, p ∈ homogeneousSubmodule ι B (m + q * N) ∧
      (I.card = q → Ideal.Quotient.mk 𝔞 p = c I) ∧ (I.card ≠ q → p = 0) := by
    intro I
    by_cases hI : I.card = q
    · obtain ⟨⟨p, hp⟩, hpc⟩ := LinearMap.mem_range.1 (hc I hI)
      exact ⟨p, hp, fun _ => hpc, fun h => (h hI).elim⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hI h).elim, fun _ => rfl⟩
  choose P w942914 hPc hP0 using hlift
  set g : Finset ι → MvPolynomial ι B := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * P (J.erase j))
  have hg0 : ∀ J : Finset ι, J.card ≠ q + 1 → g J = 0 := fun J w513829 =>
    Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [hP0 _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, smul_zero]
  have w758933 : ∀ J : Finset ι, ∃ (M : ℕ) (U : Fin (C.rank 1) → MvPolynomial ι B),
      (J.card ≠ q + 1 → U = 0) ∧ (C.diff 0).mulVec U = fun _ => (∏ i ∈ J, X i ^ M) * g J := by
    intro J
    by_cases w513829 : J.card = q + 1
    · obtain ⟨M, hM⟩ := w812574 J w513829
      have hk : w587209 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N c J =
          Ideal.Quotient.mk 𝔞 (g J) := by
        rw [← w660465]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        rw [hPc _ (by rw [Finset.card_erase_of_mem hj, w513829]; rfl)]
      have hmem : (∏ i ∈ J, X i ^ M) * g J ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← w114880, ← hk, hM]
      obtain ⟨U, hU⟩ := (hpres fun _ => (∏ i ∈ J, X i ^ M) * g J).2 fun _ => hmem
      exact ⟨M, U, fun h => (h w513829).elim, hU⟩
    · exact ⟨0, 0, fun _ => rfl, by rw [Matrix.mulVec_zero, hg0 J w513829, mul_zero]; rfl⟩
  choose M U w416294 hU using w758933
  set c' : Finset ι → Fin (C.rank 0) → w529999 ι B := fun I _ => w842644 I (-N) * L (P I)
  set e : Finset ι → Fin (C.rank 1) → w529999 ι B :=
    fun J => (w842644 J (-(N + M J : ℤ)) : w529999 ι B) • (L ∘ U J)
  have hc' : w496534 q c' :=
    ⟨fun I hI => by_contra fun h => hI (funext fun _ => by simp [c', hP0 I h]),
      fun I _ => w566693 _ _ _⟩
  have w968886 : w614657 (C.v387757 0 m) c' := fun I k => by
    by_cases hI : I.card = q
    · have := w676301
        (w374513 ((mem_homogeneousSubmodule _ _).1 (w942914 I))) I (-N)
      convert this using 1
      simp [w768258.v387757, w421934, hI]
      ring
    · simp [c', hP0 I hI, w257541]
  have he : w496534 (q + 1) e :=
    ⟨fun J w513829 => by_contra fun h => w513829 (funext fun l => by simp [e, w416294 J h]),
      fun J l => show w964890 J (w842644 J _ * L (U J l)) from w566693 _ _ _⟩
  have w859586 : ∀ J, w842644 J N * w103277 (fun I => w842644 I (-N) * L (P I)) J = L (g J) := by
    intro J
    rw [w215906]
    simp only [g, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w195655, ← mul_assoc (w842644 (J.erase j) _), w215976,
      add_neg_cancel, w556935, one_mul]
  have hcd : w103277 c' = C.w617093 0 e := by
    funext J k
    have h1 : w103277 c' J k = w103277 (fun I => w842644 I (-N) * L (P I)) J := by
      simp [w103277, c', Finset.sum_apply]
    rw [h1, ← w998119 J N (w103277 _ J), w859586, w617093, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hU, map_mul, w235775,
      ← mul_assoc, w215976]
    congr 3
    ring
  obtain ⟨b', f, hb', w176058, hf, -, hcf⟩ := hex c' e hc' w968886 he hcd
  choose w219439 w285842 using fun K l => w444592 (hb'.w658189 K l)
  choose Nf w945698 using fun K l => w444592 (hf.w658189 K l)
  set N' := ∑ K, ∑ l, w219439 K l + ∑ K, ∑ l, Nf K l
  choose r hr using fun K l => w285842 K l (N + N') (by have := w303138 w219439 K l; omega)
  choose s hs using fun K l => w945698 K l (N + N') (by have := w303138 Nf K l; omega)
  refine ⟨N', fun K => Ideal.Quotient.mk 𝔞 (r K k₀), fun K _ => ?_, fun I hI => ?_⟩
  · refine LinearMap.mem_range.2 ⟨⟨r K k₀, w181080 ?_⟩, rfl⟩
    rw [hr]
    convert w676301 (w176058 K k₀) K (N + N' : ℕ) using 1
    simp [w768258.v387757, w421934]
    ring
  ·
    have key : L ((∏ i ∈ I, X i ^ N') * P I) = L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (X j ^ (N + N') * r (I.erase j) k₀) + (C.diff 0).mulVec (s I) k₀) := by
      have h := congrArg (w842644 I (N + N' : ℕ) * ·) (congrFun (congrFun hcf I) k₀)
      simp only [Pi.add_apply, mul_add] at h
      have w869813 : w842644 I (N + N' : ℕ) * c' I k₀ = L ((∏ i ∈ I, X i ^ N') * P I) := by
        rw [map_mul, w235775, ← mul_assoc, w215976]
        congr 2
        push_cast
        ring
      have w284649 : w842644 I (N + N' : ℕ) * w103277 b' I k₀ =
          L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
            (X j ^ (N + N') * r (I.erase j) k₀)) := by
        have : w103277 b' I k₀ = w103277 (fun K => b' K k₀) I := by
          simp [w103277, Finset.sum_apply]
        rw [this, w215906, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_mul, w195655, hr]
      have hfI : w842644 I (N + N' : ℕ) * C.w617093 0 f I k₀ =
          L ((C.diff 0).mulVec (s I) k₀) := by
        have : (w842644 I (N + N' : ℕ) : w529999 ι B) • f I = L ∘ s I :=
          funext fun l => (hs I l).symm
        rw [w617093, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, this,
          ← RingHom.map_mulVec]
      rw [map_add, ← w869813, ← w284649, ← hfI, h]
    have w724196 := w646340 key
    rw [w114880, ← hPc I hI, ← map_mul, w660465, w724196, map_add, add_eq_left.2]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hpres _).1 ⟨s I, rfl⟩ k₀

end w439130.w611278.v100749
