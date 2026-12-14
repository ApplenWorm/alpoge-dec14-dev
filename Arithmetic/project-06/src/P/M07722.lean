module
public import P.M56476
public import P.M61130

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.Core (w647678)
open w439130.w966260.v542217 (w007973)
open w439130.V.v817492.w746244

private lemma w008668 (hL : w573378) (hI : w684324) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : w007973 K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : v129527 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : w300491 p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, w647678 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : w300491 p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : v174850 fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : w652623 p m (w016559 p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (v957874 p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (v804236 p m (w016559 p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (w340311 p m (w016559 p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := w016559 p m I with hw
  obtain ⟨x', w745081, hx0, hrel⟩ := w863405 (m := m) hL e x u' u y w hu hxu
  obtain ⟨w914168, w998640⟩ := hI p m K Ω ι μ Q x _ x' w hA w745081
  set mk := Ideal.Quotient.mk (w552253 p m μ Ω w) with w062960
  set U := w518335 m u (y none) with hU
  set U' : w300491 p ι (v129527 Ω fun _ : μ => m + 1) := fun l => w518335 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → v129527 Ω fun _ : μ => m + 1 := fun l => w860325 m w ((t l).coeff 0) (y (some l)) with hT
  have w416294 : U.coeff 0 = C (u.coeff 0) + w518158 m (y none) := w338291 m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [w416294, map_add, w689248, constantCoeff_C, add_zero]
  have w580929 : (Ideal.Quotient.mkₐ K (w552253 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((v129527 Ω fun _ : μ => m + 1) ⧸ w552253 p m μ Ω w) (w300491.map mk x') (w300491.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [w300491.map, WittVector.map_coeff]
      exact w017523 (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact w017523 (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have w009231 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + w518158 m (y (some l))) := by
        rw [hU', w338291, w069789]; ring
      rw [w300491.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, w009231, hT]
      simp only [w860325]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-w518158 m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + w518158 m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-w518158 m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-w518158 m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (w133353 (by rw [map_neg, w689248, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [w416294, show y none = fun _ => 0 from funext (hy h)]
        simp [w518158, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, w300491.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (w340311 p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (w300491.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← w580929, ← w201548]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (w300491.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (w340311 p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (w201548 (Ideal.Quotient.mkₐ K (w552253 p m μ Ω w)) _ R).symm
      rw [w580929]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, w300491.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := w028202 w914168 hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← w998640]
  simp only [v804236, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def w670375 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) a

private def w785423 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (v129527 K dep)
    :=
  {x | ∀ a ∈ x.support, (w670375 p a : ℤ) ≤ γ}

private lemma w462470 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : v129527 K dep} (hx : x ∈ w785423 p dep K γ) (hy : y ∈ w785423 p dep K δ) :
    x * y ∈ w785423 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold w670375 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

private lemma w804917 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : v129527 K dep} (hx : x ∈ w785423 p dep K γ) (h : γ ≤ δ) : x ∈ w785423 p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma w458114 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : v973332 dep) :
    X v ∈ w785423 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [w670375, Finsupp.weight_apply, Finsupp.sum_single_index]

private def w100584 (p m : ℕ) (ζ μ K : Type) [Field K] :
    w548559.w560912 (v129527 (v129527 K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ w785423 p (fun _ : ζ => m + 1) K (γ + w670375 p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [w670375]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := w462470 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : w670375 p b = w670375 p b₁ + w670375 p b₂ := by rw [← hb]; unfold w670375; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

private lemma w994173 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (w100584 p m ζ μ K).F :=
  fun _ _ h _ hP b => w804917 (hP b) (by linarith)

private lemma w591929 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : v129527 K fun _ : ζ => m + 1}
    (hc : c ∈ w785423 p _ K γ) : (C c : v129527 _ fun _ : μ => m + 1) ∈ (w100584 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [w670375] using hc a ha
  · simp at ha

private lemma w106643 {p m : ℕ} {ζ μ K : Type} [Field K] (v : v973332 fun _ : μ => m + 1) :
    (X v : v129527 (v129527 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (w100584 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [w670375, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

private lemma w703359 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, w548559.w265716 Φ γ m (f i)) :
    w548559.w265716 Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma w753978 {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    w548559.w265716 (w100584 p m ζ μ K) (-1) m (w317477 p (fun _ : μ => m + 1) (v129527 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [w317477, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := w106643 (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : v973332 fun _ : μ
      => m + 1)
  simpa using this

private lemma w659915 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (v129527 K fun _ : ζ => m + 1)) (c : μ → v129527 K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ w785423 p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ w785423 p _ K 2) :
    w548559.w265716 (w100584 p m ζ μ K) 1 m (w518335 m a c) := by
  unfold w518335
  refine w548559.w265716.add ?_ (w703359 _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := w591929 (μ := μ) (ha j hj)
    simpa using this
  · have h := (w548559.w265716.w742607 (m := m) (p := p) (w591929 (μ := μ) (hc k))).mul (w753978 (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma w911650 {S : Type} [CommRing S] (Φ : w548559.w560912 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma w766176 {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : v129527 K fun _ : ζ => m + 1} {c : μ → v129527 K fun _ : ζ => m + 1} (ht : t ∈ w785423 p _ K 1)
    (hc : ∀ k, c k ∈ w785423 p _ K 1) : w860325 m w t c ∈ (w100584 p m ζ μ K).F 1 := by
  unfold w860325
  have hL : w518158 m c ∈ (w100584 p m ζ μ K).F 0 := by
    unfold w518158
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (w100584 p m ζ μ K).mul (w591929 (μ := μ) (hc k))
      (w106643 (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : v973332 fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-w518158 m c) ^ i ∈ (w100584 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => w911650 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (w100584 p m ζ μ K).mul (w591929 (μ := μ) ht) hs

private lemma w605954 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (w317477 p (fun _ : ζ => m + 1) K v).coeff j ∈ w785423 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := w458114 (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [w317477, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma w820511 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (w317477 p (fun _ : ζ => m + 1) K v).coeff 0 ∈ w785423 p (fun _ : ζ => m + 1) K 1 := by
  simpa using w605954 (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma w615456 {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : v174850 fun _ : ζ => m + 1) :
    v957260 p 1 a * (p : ℝ) ^ m = w670375 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, w670375, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma w484328 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : v174850 dep) :
    Finsupp.weight (fun v : v973332 dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (w670375 p a : ℤ) := by
  simp only [w670375, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma w073980 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : v129527 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ w271546 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : v174850 fun _ : μ => m + 1)
    (hI : v957260 p 1 I ≤ θ) :
    let univ := w317477 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (w340311 p m (w016559 p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      w271546 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := w994173 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := w100584 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with w149044
  have hargs : ∀ z, w548559.w265716 Φ 1 m (w340311 p m (w016559 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact w659915 _ _ (fun j hj => w605954 _ j hj)
        (fun k => w804917 (w820511 _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          w785423 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := w462470
          (w820511 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (w820511 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact w659915 _ _ (fun j hj => w605954 _ j hj) hc
    · exact w548559.w265716.w742607 (w766176 (w820511 _) fun k => w820511 _)
  have hG : ev K _ (w340311 p m (w016559 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine w548559.w560912.w380315 Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine w591929 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [w670375]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [w484328]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := w615456 (p := p) a
      have w527694 : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (w670375 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 w527694.le
      exact_mod_cast this
  rw [w271546, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := w615456 (p := p) a
  have h3 := w615456 (p := p) I
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change v957260 p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have w860464 : (w670375 p a : ℝ) ≤ k * (p : ℝ) ^ m + w670375 p I := by exact_mod_cast h1
  have h4 : v957260 p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI w527694.le
  have : v957260 p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this w527694

theorem w960629 : w665074 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, w937202, hR⟩ := hT
  refine ⟨_, w073980 k θ R w937202 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = w016559 p m I := hw.symm
  subst hww
  rw [w008668 hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : v129527 (v129527 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have w428092 : (MvPolynomial.mapAlgHom (σ := v973332 fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, w201548 (MvPolynomial.mapAlgHom φ), w428092, w289967]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := v973332 fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, w647678 (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (w317477 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [w317477, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (w317477 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := w954486 (K := K) m (w016559 p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have w846707 : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (w317477 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((w317477 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [w846707, hy0]

end w439130.V.v817492
