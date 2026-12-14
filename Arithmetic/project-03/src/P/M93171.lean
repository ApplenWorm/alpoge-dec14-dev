module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278.w348975

open MvPolynomial w357961 w357961.w560388.w846893 w121505

section w206673

theorem w060628 {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ω : σ → ℕ} {m : ℕ} {Q : MvPolynomial σ R} (hQ : Q.IsWeightedHomogeneous ω m) (c : A)
    (z : σ → A) : aeval (fun v => c ^ ω v * z v) Q = c ^ m * aeval z Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight ω d = m := hQ (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show (∑ i ∈ d.support, ω i * d i) = ∑ i ∈ d.support, d i * ω i from
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _]
  ring

theorem w470590 {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] (a : k) (y : WittVector p k) :
    (WittVector.teichmuller p a * y).coeff 1 = a ^ p * y.coeff 1 := by
  obtain ⟨F, hF⟩ := WittVector.nth_mul_coeff p k 0
  have key : ∀ z : WittVector p k, (WittVector.teichmuller p a * z).coeff 1 =
      z.coeff 1 * a ^ p + F (WittVector.truncateFun 1 (WittVector.teichmuller p a))
        (WittVector.truncateFun 1 z) := by
    intro z
    have := hF (WittVector.teichmuller p a) z
    simp only [zero_add, pow_one, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p a 1 one_pos, zero_mul] at this
    exact this
  have w592256 : WittVector.truncateFun 1 y =
      WittVector.truncateFun 1 (WittVector.teichmuller p (y.coeff 0)) := by
    ext i
    fin_cases i
    simp [WittVector.coeff_truncateFun, WittVector.teichmuller_coeff_zero]
  have h0 := key (WittVector.teichmuller p (y.coeff 0))
  rw [← map_mul, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
    WittVector.teichmuller_coeff_pos p _ 1 one_pos, zero_mul, zero_add] at h0
  rw [key y, w592256, ← h0, add_zero, mul_comm]

theorem w655537 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    f (w880696 c d h) = w880696 (c.map f) d (h.map f) := by
  unfold w880696 w410636 w167703
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]
  simp

theorem w705936 {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a b : Fin d → R) (hb : Function.Injective b)
    (w432456 : ∀ σ, (∏ τ, (Polynomial.X - Polynomial.C (a τ))).eval (b σ) = 0) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hq : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) =
      ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hroots : (∏ τ, (Polynomial.X - Polynomial.C (a τ))).roots = Finset.univ.val.map a := by
    rw [hq, Polynomial.roots_multiset_prod_X_sub_C]
  have w713276 : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (a τ)).ne_zero
  have hle : Finset.univ.val.map b ≤ Finset.univ.val.map a := by
    rw [← hroots]
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hb Finset.univ.nodup)).2 ?_
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (Polynomial.mem_roots w713276).2 (w432456 σ)
  exact (Multiset.eq_of_le_of_card_le hle (by simp)).symm

end w206673

section w073423

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem w207310 (a b : ι →₀ ℕ) :
    w986185 T (a + b) = w986185 T a + w986185 T b := by
  unfold w986185
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun i _ _ => by split_ifs <;> simp)

theorem w018487 {n : ι} (hn : ¬ T n) (k : ℕ) :
    w986185 T (Finsupp.single n k) = 0 := by
  unfold w986185
  rw [Finsupp.sum_single_index (by simp)]
  simp [hn]

theorem w131052 (T' : ι → Prop) [DecidablePred T'] {n : ι}
    (hn : ¬ T' n) (D : ℕ) (E : MvPolynomial ι ℤ) {m' : ι →₀ ℕ}
    (hm' : m' ∈ (w784842 T n D E).support) :
    ∃ m ∈ E.support, w986185 T' m' = w986185 T' m := by
  classical
  unfold w784842 at hm'
  obtain ⟨m, hm, w272399⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm')
  have h := MvPolynomial.support_monomial_subset w272399
  rw [Finset.mem_singleton] at h
  exact ⟨m, hm, by rw [h, w207310, w018487 T' hn, add_zero]⟩

theorem w857669 (n : ι) {A : Type*} [CommRing A] (x : ι → A)
    (hx : IsUnit (x n)) (D : ℕ) (E : MvPolynomial ι ℤ)
    (hD : ∀ m ∈ E.support, w986185 T m ≤ D) :
    aeval x (w784842 T n D E) =
      x n ^ D * aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  classical
  set v := Ring.inverse (x n)
  have w573381 : x n * v = 1 := Ring.mul_inverse_cancel _ hx
  have hy : (fun i => if T i then x i * v else x i) = fun i => x i * (if T i then v else 1) := by
    funext i; split_ifs <;> simp
  rw [hy]
  conv_rhs => rw [E.as_sum]
  simp only [w784842, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpd := hD m hm
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  have w728137 : (m.prod fun i k => (x i * (if T i then v else 1)) ^ k) =
      (m.prod fun i k => x i ^ k) * v ^ w986185 T m := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, w986185, Finsupp.sum]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [w728137]
  have hD' : x n ^ D * v ^ w986185 T m = x n ^ (D - w986185 T m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd, pow_add]
    rw [mul_assoc, ← mul_pow, w573381, one_pow, mul_one]
  rw [← hD']
  ring

end w073423

section w988133

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w458704 :
    (¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false)) ∧
    (¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den true)) ∧
    (¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true w197796) ∧
    (¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den false)) ∧
    (¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den true)) ∧
    (¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false w197796) ∧
    (¬ w376566 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den false)) ∧
    (¬ w376566 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den true)) ∧
    (¬ w376566 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') w197796) := by
  simp [w761997, w376566, den, w197796]

theorem w070762 (t : w121505 𝒞 d₀ d') :
    (w761997 true t → ¬ w761997 false t) ∧ (w761997 true t → ¬ w376566 t) ∧
    (w761997 false t → ¬ w376566 t) := by
  rcases t with ⟨c, _ | _⟩ | ((_ | _) | _) <;> simp [w761997, w376566]

theorem w199423 (x : w300491 p (w121505 𝒞 d₀ d') S) (t : w121505 𝒞 d₀ d') :
    ((if w376566 t then
        (if w761997 false t then
          (if w761997 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if w761997 true t then x t * Ring.inverse (x (den true)) else x t)) *
            Ring.inverse (x w197796)
      else
        (if w761997 false t then
          (if w761997 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if w761997 true t then x t * Ring.inverse (x (den true)) else x t))) =
      w923613 x t) ∧
    ((if w761997 true t then
        (if w761997 false t then
          (if w376566 t then x t * Ring.inverse (x w197796) else x t) *
            Ring.inverse (x (den false))
          else (if w376566 t then x t * Ring.inverse (x w197796) else x t)) *
            Ring.inverse (x (den true))
      else
        (if w761997 false t then
          (if w376566 t then x t * Ring.inverse (x w197796) else x t) *
            Ring.inverse (x (den false))
          else (if w376566 t then x t * Ring.inverse (x w197796) else x t))) =
      w923613 x t) := by
  obtain ⟨h12, h13, h23⟩ := w070762 t
  unfold w923613
  by_cases h1 : w761997 true t
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : w761997 false t
    · simp [h1, h2, h23 h2]
    · by_cases h3 : w376566 t <;> simp [h1, h2, h3]

theorem w962125 (x : w300491 p (w121505 𝒞 d₀ d') S) (E : w433030 𝒞 d₀ d') :
    w335304 x E = aeval (w923613 x) E := by
  simp [w335304, aeval_def, algebraMap_int_eq]

theorem w282911 (x : w300491 p (w121505 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x w197796)) (E : w433030 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (w146543 E) = u * w335304 x E := by
  obtain ⟨w456038, -, w303567, -, -, w629055, -, -, -⟩ := w458704 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have hI : ∀ {T : w121505 𝒞 d₀ d' → Prop} [DecidablePred T] (n : w121505 𝒞 d₀ d')
      (F : w433030 𝒞 d₀ d'), w506967 T n F = w784842 T n (F.support.sup (w986185 T)) F :=
    fun _ _ => rfl
  unfold w146543
  rw [hI, w857669 _ _ _ h₁ _ _ (fun m hm => Finset.le_sup hm), hI,
    w857669 _ _ _ (by simpa [w456038] using h₂) _ _ (fun m hm => Finset.le_sup hm), hI,
    w857669 _ _ _ (by simpa [w303567, w629055] using h₃) _ _ (fun m hm => Finset.le_sup hm)]
  simp only [w456038, w303567, w629055, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, w962125]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg (fun w => _ * w)
    (congrArg (fun f => aeval f E) (funext fun t => ?_))⟩
  simpa [w456038, w303567, w629055] using (w199423 x t).1

theorem w888396 (x : w300491 p (w121505 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x w197796)) (E E' : w433030 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (w533594 E E') = u * w335304 x E ∧
      aeval x (w533594 E' E) = u * w335304 x E' := by
  obtain ⟨-, -, -, -, w353047, -, w839076, w670006, -⟩ := w458704 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have key : ∀ (F F' : w433030 𝒞 d₀ d'), aeval x (w533594 F F') =
      x w197796 ^ max (w554088 w376566 F) (w554088 w376566 F') *
      (x (den false) ^ max (w554088 (w761997 false) F)
          (w554088 (w761997 false) F') *
        (x (den true) ^ max (w554088 (w761997 true) F)
          (w554088 (w761997 true) F') * w335304 x F)) := by
    intro F F'
    unfold w533594
    have h1 : ∀ m ∈ F.support, w986185 (w761997 true) m ≤
        max (w554088 (w761997 true) F) (w554088 (w761997 true) F') :=
      fun m hm => le_max_of_le_left (Finset.le_sup hm)
    have h2 : ∀ m ∈ (w784842 (w761997 true) (den true)
        (max (w554088 (w761997 true) F) (w554088 (w761997 true) F'))
          F).support, w986185 (w761997 false) m ≤
        max (w554088 (w761997 false) F)
          (w554088 (w761997 false) F') := by
      intro m hm
      obtain ⟨m₀, hm₀, he⟩ := w131052 _ _ w353047 _ _ hm
      rw [he]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    have h3 : ∀ m ∈ (w784842 (w761997 false) (den false)
        (max (w554088 (w761997 false) F) (w554088 (w761997 false) F'))
        (w784842 (w761997 true) (den true)
          (max (w554088 (w761997 true) F) (w554088 (w761997 true) F'))
            F)).support, w986185 w376566 m ≤
        max (w554088 w376566 F) (w554088 w376566 F') := by
      intro m hm
      obtain ⟨m₁, hm₁, he⟩ := w131052 _ _ w839076 _ _ hm
      obtain ⟨m₀, hm₀, w681963⟩ := w131052 _ _ w670006 _ _ hm₁
      rw [he, w681963]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    rw [w857669 _ _ _ h₃ _ _ h3, w857669 _ _ _ (by simpa [w839076] using h₂) _ _ h2,
      w857669 _ _ _ (by simpa [w670006, w353047] using h₁) _ _ h1, w962125]
    simp only [w353047, w839076, w670006, ↓reduceIte]
    exact congrArg (fun w => _ * (_ * (_ * w)))
      (congrArg (fun f => aeval f F) (funext fun t => by
        simpa [w353047, w839076, w670006] using (w199423 x t).2))
  refine ⟨x w197796 ^ max (w554088 w376566 E) (w554088 w376566 E') *
      (x (den false) ^ max (w554088 (w761997 false) E)
        (w554088 (w761997 false) E') *
      x (den true) ^ max (w554088 (w761997 true) E)
        (w554088 (w761997 true) E')),
    (h₃.pow _).mul ((h₂.pow _).mul (h₁.pow _)), ?_, ?_⟩
  · rw [key]; ring
  · rw [key, max_comm (w554088 w376566 E'),
      max_comm (w554088 (w761997 false) E'),
      max_comm (w554088 (w761997 true) E')]
    ring

theorem w517687 (c : Bool) : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold w026991
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

def w371438 (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Polynomial (w433030 𝒞 d₀ d') →+* WittVector p S :=
  (Polynomial.evalRingHom ρ).comp (Polynomial.mapRingHom (w335304 x))

theorem w060701 (x : w300491 p (w121505 𝒞 d₀ d') S) (c : Bool)
    (h : Polynomial (w433030 𝒞 d₀ d')) (ρ : WittVector p S)
    (hh : ∀ k, w335304 x (w208096 c h k) = 0)
    (hρ : ((w026991 c).map (w335304 x)).eval ρ = 0) : w371438 x ρ h = 0 := by
  have hm := w517687 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have w795580 : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree = d' := by
    unfold w026991
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  have w579418 : (h %ₘ w026991 c).map (w335304 x) = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < d'
    · exact hh ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      calc _ < _ := Polynomial.degree_modByMonic_lt h hm
        _ = d' := w795580
        _ ≤ i := by exact_mod_cast not_lt.1 hi
  have hsplit := Polynomial.modByMonic_add_div h (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  simp only [w371438, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [← hsplit, Polynomial.map_add, Polynomial.map_mul, w579418, Polynomial.eval_add,
    Polynomial.eval_mul, hρ]
  simp

end w988133

section Sections

variable {𝒞 : Cone} {p : ℕ} [Fact p.Prime] {g e b : ℕ} {P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth}

theorem w478905 {A : Type*} [CommRing A] (μ : A) (y : 𝒞.θ ⊕ 𝒞.η → A) (f : 𝒞.Φ) :
    aeval (fun l => μ ^ 𝒞.v668546 l * y l) (𝒞.W f) = μ ^ 𝒞.k₁ * aeval y (𝒞.W f) :=
  w060628 (𝒞.w945878 f) μ y

theorem w695044 (hP : 𝒞.w103428 p g e b P) (f : 𝒞.Φ) {S : Type}
    [CommRing S] [CharP S p] [Algebra (w080701.w702044 p) S] (u : S) (z : w300491 p (𝒞.θ ⊕ 𝒞.η) S) :
    ev (w080701.w702044 p) 𝒞.depth (fun l => WittVector.teichmuller p u ^ 𝒞.v668546 l * z l) (P f) =
      u ^ (p * e + b) * ev (w080701.w702044 p) 𝒞.depth z (P f) := by
  have hcoeff : ∀ v : w357961.w560388.w846893.v973332 𝒞.depth,
      (WittVector.teichmuller p u ^ 𝒞.v668546 v.1.1 * z v.1.1).coeff v.1.2 =
        u ^ (𝒞.v668546 v.1.1 * p ^ v.1.2) * (z v.1.1).coeff v.1.2 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have hj2 : j < 2 := lt_of_lt_of_le hj (by rcases l with l | l <;> simp [Cone.depth])
    simp only
    interval_cases j
    · rw [WittVector.mul_coeff_zero, ← map_pow, WittVector.teichmuller_coeff_zero]
      simp
    · rw [← map_pow, w470590, ← pow_mul]
      simp
  have h := w060628 (hP.1 f).1 u
    (fun v : w357961.w560388.w846893.v973332 𝒞.depth => (z v.1.1).coeff v.1.2)
  rwa [← funext hcoeff] at h

theorem w139448 (hP : 𝒞.w103428 p g e b P) (f : 𝒞.Φ) {S : Type} [Field S]
    [CharP S p] [Algebra (w080701.w702044 p) S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.w884527 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) :
    ev (w080701.w702044 p) 𝒞.depth (fun l => μ ^ 𝒞.v668546 l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (w080701.w702044 p) 𝒞.depth y (P f) := by
  have ht : (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ hμ]
  have hμt : μ = WittVector.teichmuller p (μ.coeff 0) *
      (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hμ, map_one, mul_one]
  have w167635 : (fun l => μ ^ 𝒞.v668546 l * y l) = fun l =>
      WittVector.teichmuller p (μ.coeff 0) ^ 𝒞.v668546 l *
        ((μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) ^ 𝒞.v668546 l * y l) := by
    funext l
    conv_lhs => rw [hμt]
    rw [mul_pow, mul_assoc]
  rw [w167635, w695044 hP f, (hP.2 S y hy).2 f _ ht]

theorem w763376 (hP : 𝒞.w103428 p g e b P) {S : Type} [Field S]
    [CharP S p] [Algebra (w080701.w702044 p) S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.w884527 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) (A A' : 𝒞.Φ → WittVector p S)
    (G G' : WittVector p S) (hG : G.coeff 0 ≠ 0)
    (hA : ∑ f, A f * aeval y (𝒞.W f) ^ g = G ^ g)
    (hA' : ∑ f, A' f * aeval (fun l => μ ^ 𝒞.v668546 l * y l) (𝒞.W f) ^ g = G' ^ g) :
    (∑ f, (A' f).coeff 0 ^ p * ev (w080701.w702044 p) 𝒞.depth (fun l => μ ^ 𝒞.v668546 l * y l) (P f)) *
        G.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      (∑ f, (A f).coeff 0 ^ p * ev (w080701.w702044 p) 𝒞.depth y (P f)) * G'.coeff 0 ^ (p * g) *
        μ.coeff 0 ^ (p * e + b) := by
  classical
  have hT : ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (w080701.w702044 p) 𝒞.depth y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (w080701.w702044 p) 𝒞.depth y (P f') :=
    (hP.2 S y hy).1
  have hE : ∀ f, ev (w080701.w702044 p) 𝒞.depth (fun l => μ ^ 𝒞.v668546 l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (w080701.w702044 p) 𝒞.depth y (P f) :=
    fun f => w139448 hP f y hy μ hμ
  have h0 : ∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g = G.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have w918091 : ∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g =
      G'.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA'
    simp only [w478905] at this
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hp0 : ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) =
      G.coeff 0 ^ (p * g) := by
    calc ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p :=
          Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p := (sum_pow_char _ _ _).symm
      _ = G.coeff 0 ^ (p * g) := by rw [h0, ← pow_mul']
  have w595742 : μ.coeff 0 ^ (p * g * 𝒞.k₁) *
      ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) = G'.coeff 0 ^ (p * g) := by
    calc μ.coeff 0 ^ (p * g * 𝒞.k₁) *
          ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p :=
          (sum_pow_char _ _ _).symm
      _ = G'.coeff 0 ^ (p * g) := by rw [w918091, ← pow_mul']
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset 𝒞.Φ),
      (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    apply pow_ne_zero (p * g) hG
    rw [← hp0]
    exact Finset.sum_eq_zero fun f hf => by rw [hcon f hf, mul_zero]
  have w593734 : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      ∑ f, (A f).coeff 0 ^ p * ev (w080701.w702044 p) 𝒞.depth y (P f) =
      G.coeff 0 ^ (p * g) * ev (w080701.w702044 p) 𝒞.depth y (P f₀) := by
    rw [← hp0, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by linear_combination (A f).coeff 0 ^ p * hT f f₀
  have w362322 : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      (∑ f, (A' f).coeff 0 ^ p * (μ.coeff 0 ^ (p * e + b) *
        ev (w080701.w702044 p) 𝒞.depth y (P f))) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      μ.coeff 0 ^ (p * e + b) * G'.coeff 0 ^ (p * g) * ev (w080701.w702044 p) 𝒞.depth y (P f₀) := by
    rw [← w595742]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      linear_combination (A' f).coeff 0 ^ p * μ.coeff 0 ^ (p * e + b) *
        μ.coeff 0 ^ (p * g * 𝒞.k₁) * hT f f₀
  apply mul_left_cancel₀ hf₀
  simp only [hE]
  linear_combination G.coeff 0 ^ (p * g) * w362322 -
    G'.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * e + b) * w593734

end Sections

end w439130.w611278.w348975
