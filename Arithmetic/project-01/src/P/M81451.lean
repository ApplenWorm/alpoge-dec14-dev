module
public import P.M56476

@[expose] public section

noncomputable section
namespace w439130.V.v817492.w579700
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606 w439130.w966260.w738162 w439130.V.w618655
open w439130.w966260.v542217 (w007973 w092630)
open w439130.w966260.Core (w647678)
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma w769093 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : v973332 fun _ : ι => m + 1) :
    v957874 p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma w725199 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    v957874 p m J (C s : v129527 S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma w168307 {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : v129527 S fun _ : ι => m + 1) :
    v957874 p m B (v957874 p m J P) = v957874 p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (v957874 p m B).comp (v957874 p m J) = v957874 p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, w769093, w769093, map_sum]
    simp only [map_mul, w725199, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [w769093]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma w049934 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : v129527 S fun _ : ι => m + 1) :
    (v957874 p m J P).map f = v957874 p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (v957874 p m J).toRingHom =
      (v957874 p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w725199,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w769093,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma w968919 {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : w300491 p ι S) (Q : v129527 K dep) :
    f (ev K dep z Q) = ev K dep (w300491.map (f : S →+* S') z) Q := by
  simp only [w357961.w560388.w846893.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma w353929 {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : w300491 p ι S) (Q : w007973 K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (w300491.map (f : S →+* S') x) Q := by
  have h := w968919 (MvPolynomial.mapAlgHom (σ := v973332 fun _ : ι => m + 1) f)
    (w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x + w317477 p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : w300491.map ((MvPolynomial.mapAlgHom (σ := v973332 fun _ : ι => m + 1) f :
      v129527 S (fun _ : ι => m + 1) →ₐ[K] v129527 S' fun _ : ι => m + 1) :
      v129527 S (fun _ : ι => m + 1) →+* v129527 S' fun _ : ι => m + 1)
      (w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x + w317477 p _ S) =
      w300491.map (C : S' →+* v129527 S' fun _ : ι => m + 1) (w300491.map (f : S →+* S') x) + w317477 p _ S' := by
    funext l
    simp only [w300491.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, w357961.w560388.w846893.w317477, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma w966602 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : v129527 S fun _ : ι => m + 1) : (v804236 p m w P).map f = v804236 p m w (P.map f) := by
  classical
  ext a
  simp only [v804236, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma w277115 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : v129527 S fun _ : ι => m + 1} (h : w652623 p m w P) : w652623 p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma w673077 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : w300491 p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : w007973 K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply w357961.w560388.w846893.w480998
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [w300491.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma w588342 {ι S : Type} [CommRing S] (v : v973332 fun _ : ι => m + 1) :
    (w357961.w560388.w846893.w317477 p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold w357961.w560388.w846893.w317477
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma w122161 {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : v174850 fun _ : ι => m + 1) :
    ev K _ (w317477 p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [w357961.w560388.w846893.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (w588342 (p := p) v)

lemma w307439 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : w300491 p ι S)
    (Q : w007973 K (m + 1) ι) (a : v174850 fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := v393700 (w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x) (w317477 p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [w357961.w560388.w846893.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, w122161, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [w258541, h, map_zero]

lemma w456869 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : w300491 p ι S) (Q : w007973 K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, w731930 p a l ≤ w731930 p b l := by
  intro a ha
  rw [mem_support_iff, w307439] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := w166669 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma w466486 {ι K : Type} [Field K] (Q : w007973 K (m + 1) ι)
    (a : v174850 fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : w300491 p ι K) Q = Q := by
    have h0 : w300491.map (C : K →+* v129527 K fun _ : ι => m + 1) (0 : w300491 p ι K) + w317477 p _ K =
        w317477 p _ K := by
      funext l
      simp [w300491.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [w357961.w560388.w846893.ev]
    congr 2
    funext v
    exact w588342 v
  have h2 := w307439 (p := p) (m := m) (0 : w300491 p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [w357961.w560388.w846893.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma w765902 {ι : Type} [DecidableEq ι] (a : v174850 fun _ : ι => m + 1)
    (v : v973332 fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ w731930 p a v.1.1 := by
  classical
  rw [w731930, Finsupp.weight_apply, Finsupp.sum]
  by_cases w573381 : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) w573381)
    simp
  · rw [Finsupp.notMem_support_iff.mp w573381, zero_mul]
    exact Nat.zero_le _

lemma w551340 {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : w300491 p ι Ω)
    (Q : w007973 K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, w652623 p m w (shift p m x Q) ∧ v804236 p m w (shift p m x Q) ≠ 0 := by
  classical
  have w713276 : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (w731930 p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := w166669 ha'
      have hle : w731930 p I ≤ w731930 p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have w112245 := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, w731930 p a' l = 0 := by
        intro l
        have h1 := w112245 l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra w573381
      have h1 := w765902 (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero w573381) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at w573381
      omega
    have w134881 : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [w466486 (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, v925346]
    rw [w307439, w134881] at h1
    simp only [w357961.w560388.w846893.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp w713276)
  obtain ⟨a₀, ha₀, w159613⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => w724118 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => w724118 p m v.1.2) a₀,
    fun a ha => w159613 a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : v129527 Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [v925346] at h1
  rw [v804236, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma w010993 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : v174850 dep)
    (U : Finset ι) :
    ∑ k ∈ U, w731930 p a k =
      Finsupp.weight (fun v : v973332 dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma w043993 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma w106098 {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma w459997 {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := w106098 ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma w824779 {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact w106098 ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma w085237 {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : v129527 S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (v957874 p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, w731930 p a k ≤ ∑ l ∈ V, w731930 p b l := by
  classical
  set w929663 : v973332 (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set w134490 : v973332 (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : v973332 (fun _ : ι => m + 1), ∀ a ∈ (v957874 p m J (X v)).support,
      Finsupp.weight w929663 a ≤ w134490 v := by
    intro v a ha
    simp only [v957874, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have w333658 := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst w333658
    rw [zero_add]
    erw [w043993]
    simp only [w929663, w134490]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have w295639 : ∀ (b : v174850 fun _ : ι => m + 1) (c : S), ∀ a ∈ (v957874 p m J (monomial b c)).support,
      Finsupp.weight w929663 a ≤ Finsupp.weight w134490 b := by
    intro b c a ha
    simp only [v957874, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (v129527 S fun _ : κ => m + 1) c).support, Finsupp.weight w929663 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := w824779 w929663 b.support (fun v => (v957874 p m J (X v)) ^ b v) (fun v => b v * w134490 v)
      (fun v _ => w459997 w929663 (hX v) (b v))
    have := w106098 w929663 h1 (by simpa [Finsupp.prod, v957874] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [w010993, w010993]
  exact w295639 b _ a hab

lemma w723958 {ι : Type} [Fintype ι] [DecidableEq ι] (I : v174850 fun _ : ι => m + 1) :
    v957260 p (1 : ι → ℝ) I = ((∑ i, w731930 p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, w731930 p I i) = ∑ i ∈ Finset.univ, w731930 p I i from rfl, w010993]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma w704981 {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma w682418 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : v129527 S fun _ : ι => m + 1) :
    ∀ a ∈ (v957874 p m J (v804236 p m w P)).support,
      Finsupp.weight (fun v => w724118 p m v.1.2) a = w := by
  intro a ha
  have hom := w704981
    (w := fun v : v973332 (fun _ : ι => m + 1) => w724118 p m v.1.2)
    (w' := fun v : v973332 (fun _ : κ => m + 1) => w724118 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : v973332 (fun _ : κ => m + 1) => w724118 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : v973332 (fun _ : κ => m + 1) => w724118 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def w730377 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    v973332 (fun _ : μ => m + 1) → v973332 (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma w841205 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (w730377 m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [w730377, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma w013011 {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : v129527 S fun _ : μ => m + 1) :
    v957874 p m (fun i j => a (e.symm i) (e.symm j)) (rename (w730377 m e) P) =
      rename (w730377 m e) (v957874 p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [v957874, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [w730377]
  · exact (rename_X (R := S) (w730377 m e) (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma w569072 {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : v174850 fun _ : μ => m + 1) (i : μ) :
    w731930 p (Finsupp.mapDomain (w730377 m e) I) (e i) = w731930 p I i := by
  unfold w731930
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [w730377]

lemma w044999 (hT : w971137) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : v129527 S fun _ : μ => m + 1)
    (I : v174850 fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => w731930 p I' (e.symm i)) ≤
      toLex (fun i => w731930 p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (v957874 p m a P).coeff I = (∏ i, a i i ^ w731930 p I i) * P.coeff I := by
  classical
  have w895881 : ∀ J : v174850 fun _ : μ => m + 1,
      w731930 p (Finsupp.mapDomain (w730377 m e) J) = fun i => w731930 p J (e.symm i) := by
    intro J
    funext i
    simpa using w569072 (p := p) e J (e.symm i)
  have key := hT p m n S (rename (w730377 m e) P) (Finsupp.mapDomain (w730377 m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [w013011, coeff_rename_mapDomain _ (w841205 m e),
      coeff_rename_mapDomain _ (w841205 m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [w569072]
  · intro I' hI'
    rw [support_rename_of_injective (w841205 m e), Finset.mem_image] at hI'
    obtain ⟨J, w513829, rfl⟩ := hI'
    rw [w895881, w895881]
    exact hI J w513829
  · intro i j hij
    apply ha
    simpa using hij

lemma w114568 (hT : w971137) {r' r : ℕ} {S : Type} [CommRing S]
    (P : v129527 S fun _ : Fin r' ⊕ Fin r => m + 1) (I : v174850 fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => w731930 p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => w731930 p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (v957874 p m a P).coeff I = (∏ i, a i i ^ w731930 p I i) * P.coeff I :=
  w044999 hT finSumFinEquiv P I a hI ha


end Helpers

end w439130.V.v817492.w579700
