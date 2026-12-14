module
public import P.M68455
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat Pointwise

variable {g M : ℕ}

private theorem w586498 {σ : Type} {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial σ ℤ} (h : v992012 a F) :
    v992012 b F :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem w721313 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : v992012 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hab hb, hz⟩

private theorem w570336 {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((Polynomial.cyclotomic n ℤ).coeff i).natAbs ≤ 2 ^ n := by
  have hm := Polynomial.cyclotomic.monic n ℤ
  have hroots : ∀ z ∈ ((Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.map_cyclotomic] at hz
    have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
    rw [Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero n ℂ), Polynomial.isRoot_cyclotomic_iff] at hz
    exact (hz.norm'_eq_one hn.ne').le
  have h := Polynomial.coeff_le_of_roots_le i hm (IsAlgClosed.splits _) hroots
  rw [Polynomial.coeff_map, one_pow, one_mul, eq_intCast, Complex.norm_intCast] at h
  have h2 : (((Polynomial.cyclotomic n ℤ).natDegree.choose i : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num)
      ((Polynomial.natDegree_cyclotomic n ℤ).le.trans (Nat.totient_le n)))
  have h3 : (((Polynomial.cyclotomic n ℤ).coeff i).natAbs : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans h2
  exact_mod_cast h3

private def w595889 (g : ℕ) : w951984 g →+* w660187 g := w415910 g

private theorem w559427 (P : w466598 g M) :
    v064536 (fun l => w415910 g (P.w763552 l)) = P.v714870 := by
  ext G
  have h : aeval (fun l => w595889 g (P.w763552 l)) G = w595889 g (aeval P.w763552 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  change aeval (fun l => w595889 g (P.w763552 l)) G = 0 ↔ _
  rw [h, map_eq_zero_iff _ (w595889 g).injective, P.v583550]

private theorem w024803 (P : w466598 g M) (k : Type) [Field k] (ω : k) :
    v288850 (fun l => w415910 g (P.w763552 l)) (X (Sum.inr P.root)) ω = w970432 P k ω := by
  rw [v288850, w559427]
  rfl

private theorem w641999 {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have w802658 : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 w802658).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem w637039 (P : w466598 g M) (s : P.v185394) :
    w677134 (P.v668546 s) (P.w763552 s) := by
  cases s with
  | inl a => exact w016911 (w246717 M a)
  | inr y => exact P.w857739 y

private def w385722 (P : w466598 g M) (R : Type) [CommRing R] :
    MvPolynomial P.v185394 R →ₐ[R] MvPolynomial P.v185394 R :=
  aeval fun i => if P.v668546 i = 0 then X i else 0

private theorem w923229 (P : w466598 g M) {G : MvPolynomial P.v185394 ℤ} (hG : G ∈ P.v714870) :
    w385722 P ℤ G ∈ P.v714870 := by
  rw [w385722, w641999, P.v583550]
  exact w327363 (w637039 P) ((P.v583550 G).1 hG) 0

private theorem w755014 (P : w466598 g M) {G : MvPolynomial P.v185394 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.v668546 d) : w385722 P ℤ G = 0 := by
  classical
  rw [w385722, w641999, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem w542587 (P : w466598 g M) (k : Type) [CommRing k] (G : MvPolynomial P.v185394 ℤ) :
    w385722 P k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (w385722 P ℤ G) := by
  set f := (w385722 P k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (w385722 P ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', w385722, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem w934169 (P : w466598 g M) {k : Type} [Field k] (ω : k) :
    w970432 P k ω ≤ (w970432 P k ω).comap (w385722 P k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, w542587]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (w923229 P hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : w385722 P k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [w385722, w466598.v668546, P.w847378]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem w184961 (P : w466598 g M) {k : Type} [Field k] (ω : k)
    [Nontrivial (MvPolynomial P.v185394 k ⧸ w970432 P k ω)]
    {G₁ G₂ : MvPolynomial P.v185394 ℤ} {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hG₁ : G₁.IsWeightedHomogeneous P.v668546 d₁) (hG₂ : G₂.IsWeightedHomogeneous P.v668546 d₂) :
    Ideal.span {Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  let π := Ideal.quotientMap (w970432 P k ω) (w385722 P k).toRingHom
    (w934169 P ω)
  have w441061 : ∀ (G : MvPolynomial P.v185394 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.v668546 d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w542587,
      w755014 P hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact w441061 G₁ d₁ h₁ hG₁; exact w441061 G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.v185394 k ⧸ w970432 P k ω) ∈ RingHom.ker π :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private theorem w095443 {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have w477261 : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ w477261).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem w195552 {R : Type*} [CommRing R] (F : Ideal R) (a t : R) :
    Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F t) = 0 ↔
      t ∈ F ⊔ Ideal.span {a} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

private theorem w837315 {R : Type*} [CommRing R] {F : Ideal R} {a b : R}
    (h : ∀ x, b * x ∈ F ⊔ Ideal.span {a} → x ∈ F ⊔ Ideal.span {a}) :
    IsSMulRegular ((R ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F b) := by
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, w195552] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, w195552]
  exact h _ hz

theorem w829783 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M}
    {s B : ℕ} (hP : w340785 P s) (hsB : s ≤ B) (w926297 : w131898 g M)
    {σ₀ : w935068 g 2 → w935068 g M} {n₂ : (w935068 g 2 → w935068 g M) → ℤ}
    (w286148 : w496447 P σ₀ n₂)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    (w703229 : ∀ f, v992012 B (W f)) (D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ)
    (hD : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E))
    (w826361 : ∀ E, v992012 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.v185394 ℤ)
    (hch : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
      aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n))
    (w437142 : ∀ k, v992012 B (ch k))
    (k₁ k₂ : Fin r) (hk₁ : aeval P.w763552 (ch k₁) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1)
    (hk₂ : aeval P.w763552 (ch k₂) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂))
    (hh₁ : (ch k₁).IsWeightedHomogeneous P.v668546 (4 ^ g)) (hh₂ : (ch k₂).IsWeightedHomogeneous P.v668546 (4 ^ g)) :
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        (w970432 P k ω).IsPrime ∧
        (∀ k', ch k' ∉ P.v714870 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ w970432 P k ω) ∧
        (∀ f, W f ∉ P.v714870 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ w970432 P k ω) ∧
        (∀ E, D E ∉ P.v714870 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ w970432 P k ω) ∧
        RingTheory.Sequence.IsRegular (MvPolynomial P.v185394 k ⧸ w970432 P k ω)
          [Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
            Ideal.Quotient.mk (w970432 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))] := by
  classical
  have w239323 : w352590 G := hT.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, y, hy, w887369⟩ := hP.sized
  let w725258 : w198150 := w198150.mk (w660187 g) τ y hy
  let w : P.v185394 → w660187 g := fun l => w415910 g (P.w763552 l)
  set b := G^[2] B with w749989
  have hg2 : 2 ≤ g := w926297.1
  have w646646 : 0 < M := w926297.2.1
  have w721173 := hP.level
  have w287275 : B ≤ b := hG.w016201 2 B
  have w718680 : s ≤ b := hsB.trans w287275
  have w376869 : 8 ≤ G^[1] B := by
    refine le_trans ?_ (hG.2 B)
    calc 8 ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w752613 : M ^ 2 ≤ G^[1] B := hG.v049081 (i := 0) (by simp; omega) (by simp; omega)
  have w730907 : 8 * M ^ 2 ≤ b := hG.v904578 (i := 1) w376869 w752613
  have w400032 : w725258.w889322 b w := by
    refine ⟨w887369.1.trans w718680, le_trans ?_ (w887369.2.1.trans w718680), fun l => w968506 w718680 (w887369.2.2 (Sum.inl l))⟩
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have hu : v992012 b (X (Sum.inr P.root) : MvPolynomial P.v185394 ℤ) := w721313 (by omega) _
  have w598900 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).Monic := Polynomial.cyclotomic.monic _ ℤ
  have w469143 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ b :=
    ((Polynomial.natDegree_cyclotomic _ ℤ).le.trans (Nat.totient_le _)).trans w730907
  have w140745 : ∀ i, ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).coeff i).natAbs ≤ 2 ^ b := fun i =>
    (w570336 (by positivity) i).trans (Nat.pow_le_pow_right (by norm_num) w730907)
  have hζ : IsPrimitiveRoot (w (Sum.inr P.root)) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
    push_cast at h
    have h' := h.map_of_injective ((w595889 g).comp (algebraMap ℂ (w951984 g))).injective
    convert h' using 1
    simp only [w, w466598.w763552, Sum.elim_inr, P.w139191, w794249]
    rfl
  have hrel : Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.v185394 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      v064536 w := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (by positivity))
  have hcx : ∀ ω : ℂ, Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (v288850 w (X (Sum.inr P.root)) ω).IsPrime := fun ω hω => by
    rw [w024803]
    exact w799281 w926297 P ω hω
  have key := w239323 w725258 b P.v185394 w (X (Sum.inr P.root)) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) w400032 hu w598900 w469143
    w140745 hrel hcx
  have w075897 : G b = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun p hp w237598 => ?_⟩
  have w539633 : b < p := by
    by_contra hle
    exact w237598 (Nat.dvd_factorial hp.pos ((not_lt.1 hle).trans (w075897 ▸ (hG.v269580 b).le)))
  have w435719 : ¬p ∣ 8 * M ^ 2 := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  have hk : ((G b)! : k) ≠ 0 := by
    rw [w075897, Ne, CharP.cast_eq_zero_iff k p]
    exact w237598
  obtain ⟨hprime, hout⟩ := key k ω hk hω
  rw [w024803] at hprime hout
  have w454521 : ∀ h, v992012 B h → h ∉ P.v714870 →
      MvPolynomial.map (Int.castRingHom k) h ∉ w970432 P k ω := fun h hb hn =>
    (hout h (w586498 w287275 hb) (by rwa [w559427])).1
  have hc₁ : ch k₁ ∉ P.v714870 := by
    rw [P.v583550, hk₁]
    exact fun h => w286148.2.2.1 ((map_eq_zero_iff _ (IsFractionRing.injective (w034115 g) (w951984 g))).1 h)
  refine ⟨hprime, fun k' hk' => w454521 _ (w437142 k') hk', fun f hf => w454521 _ (w703229 f) hf,
    fun E hE => w454521 _ (w826361 E) hE, ?_⟩
  have hreg := (hout (ch k₁) (w586498 w287275 (w437142 k₁)) (by rwa [w559427])).2 (ch k₂)
    (w586498 w287275 (w437142 k₂)) (w534947 w286148 (ch k₁) (ch k₂) hk₁ hk₂)
  have : IsDomain (MvPolynomial P.v185394 k ⧸ w970432 P k ω) := Ideal.Quotient.isDomain _
  refine w095443 ?_ (w837315 hreg)
    (w184961 P ω (by positivity) (by positivity) hh₁ hh₂)
  intro x y hxy
  exact mul_left_cancel₀ (fun h0 => w454521 _ (w437142 k₁) hc₁ (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxy

end w439130.w611278.w808686
