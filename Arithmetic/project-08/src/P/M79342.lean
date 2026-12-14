module
public import P.M52602

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

section Values
variable {L L' F : Type} [Field L] [Field L'] [Field F]

private theorem w557432 {z : v294081 L F} {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [v294081.val, h]

private theorem v013988 (z : v294081 L F) (y : z.A) : z.val (y : L) = z.φ y := w557432 y.2

private theorem v854966 {z : v294081 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [w557432 (z.A.add_mem ha hb), w557432 ha, w557432 hb, ← map_add]; rfl

private theorem v939105 {z : v294081 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [w557432 (z.A.mul_mem ha hb), w557432 ha, w557432 hb, ← map_mul]; rfl

private theorem v286949 {z : v294081 L F} {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [w557432 (z.A.neg_mem ha), w557432 ha, ← map_neg]; rfl

private theorem v767216 (z : v294081 L F) : z.val 0 = 0 := by
  rw [w557432 z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem v511997 (z : v294081 L F) : z.val 1 = 1 := by
  rw [w557432 z.A.one_mem, ← map_one z.φ]; rfl

private theorem v122144 {z : v294081 L F} {a : L} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have w713276 : a ≠ 0 := by rintro rfl; exact h0 (v767216 z)
  have h := v939105 ha ha'
  rw [mul_inv_cancel₀ w713276, v511997] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem w722807 {ι : Type} [Fintype ι] [DecidableEq ι] (z : v294081 L F) (N : Matrix ι ι L)
    (h : ∀ i j, N i j ∈ z.A) : z.val N.det = (Matrix.of fun i j => z.val (N i j)).det := by
  let N₀ : Matrix ι ι z.A := Matrix.of fun i j => ⟨N i j, h i j⟩
  have hN : N = z.A.subtype.mapMatrix N₀ := by ext i j; rfl
  have w573381 : (Matrix.of fun i j => z.val (N i j)) = z.φ.mapMatrix N₀ := by
    ext i j; exact w557432 (h i j)
  rw [w573381, ← RingHom.map_det, hN, ← RingHom.map_det]
  exact v013988 z _

private theorem w427006 {ι : Type} [Fintype ι] (z : v294081 L F) (f : ι → L) (h : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have hf : ∏ i, f i = z.A.subtype (∏ i, (⟨f i, h i⟩ : z.A)) := by rw [map_prod]; rfl
  rw [hf]
  refine (v013988 z _).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (w557432 (h i)).symm

private def w126239 (z : v294081 L F) (z' : v294081 L' F) (ψ : L →+* L') : Subring L where
  carrier := {a | a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1,
    by rw [map_mul]; exact z'.A.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul, v939105 ha.2.1 hb.2.1, v939105 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [map_one]; exact z'.A.one_mem, by rw [map_one, v511997, v511997]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1,
    by rw [map_add]; exact z'.A.add_mem ha.2.1 hb.2.1,
    by rw [map_add, v854966 ha.2.1 hb.2.1, v854966 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [map_zero]; exact z'.A.zero_mem,
    by rw [map_zero, v767216, v767216]⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by rw [map_neg]; exact z'.A.neg_mem ha.2.1,
    by rw [map_neg, v286949 ha.2.1, v286949 ha.1, ha.2.2]⟩

private theorem w433300 {z : v294081 L F} {z' : v294081 L' F} {ψ : L →+* L'} {a : L} :
    a ∈ w126239 z z' ψ ↔ a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a := Iff.rfl

private theorem w725358 {z : v294081 L F} {z' : v294081 L' F} {ψ : L →+* L'}
    (hz : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hz' : ∀ a ∈ z'.A, z'.val a ≠ 0 → a⁻¹ ∈ z'.A)
    {a : L} (ha : a ∈ w126239 z z' ψ) (h0 : z.val a ≠ 0) : a⁻¹ ∈ w126239 z z' ψ := by
  obtain ⟨h1, h2, h3⟩ := w433300.1 ha
  have w918091 : z'.val (ψ a) ≠ 0 := h3 ▸ h0
  have w674330 := hz a h1 h0
  have w399631 := hz' _ h2 w918091
  refine w433300.2 ⟨w674330, by rw [map_inv₀]; exact w399631, ?_⟩
  rw [map_inv₀, v122144 h2 w399631 w918091, v122144 h1 w674330 h0, h3]

end Values

section Algebra

private theorem w879434 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A = S.subtype.mapMatrix A₀ := by ext i j; rfl
  rw [hA, ← RingHom.map_det]
  exact (A₀.det).2

private theorem w311148 {R ι : Type} [Field R] [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A.adjugate = S.subtype.mapMatrix A₀.adjugate := by
    rw [RingHom.map_adjugate]; congr 1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hA]
  exact S.mul_mem hd (A₀.adjugate i j).2

private theorem w930582 {R R' ι : Type} [Field R] [Field R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R')
    (A : Matrix ι ι R) (i j : ι) : (f.mapMatrix A)⁻¹ i j = f (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  simp [Ring.inverse_eq_inv', map_inv₀]

private theorem w910200 {k L ι : Type} [Field k] [Field L] [Algebra k L] (s : Finset ι)
    (c : ι → L) (d : ι → Derivation k L L) (g : L) :
    (∑ j ∈ s, c j • d j) g = ∑ j ∈ s, c j * d j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

private theorem w400073 {k L : Type} [Field k] [Field L] [Algebra k L]
    (d : Derivation k L L) (s : Set L) (hs : ∀ g ∈ s, d g ∈ Subring.closure s) :
    ∀ g ∈ Subring.closure s, d g ∈ Subring.closure s := by
  intro g hg
  induction hg using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem v467320 {S σ : Type} [CommRing S] (R : Subring S) (p : MvPolynomial σ S) :
    p ∈ (MvPolynomial.map R.subtype).range ↔ ∀ β, p.coeff β ∈ R := by
  constructor
  · rintro ⟨p₀, rfl⟩ β
    rw [MvPolynomial.coeff_map]
    exact (p₀.coeff β).2
  · intro h
    refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β ⟨p.coeff β, h β⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff p

private theorem w114309 {R S A J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S)
    (v : J → A → R) (H : MvPolynomial A R) :
    w578634 (fun j a => f (v j a)) (MvPolynomial.map f H) = MvPolynomial.map f
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [w578634]
  | add p r hp hr =>
    simp only [w578634] at hp hr ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hr]
  | mul_X p a hp =>
    simp only [w578634] at hp ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X]
    simp [map_sum]

private theorem w107278 {L F A : Type} [Field L] [Field F] (z : v294081 L F)
    (H : MvPolynomial A L)
    (β : A →₀ ℕ) : (w953457 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [w953457, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, v767216]

end Algebra

section Transport
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {P' : v499093 𝓑.D (𝓑.v185394 ⊕ ι')}
  (ψ : P.L →+* P'.L)

private theorem w880695 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) :
    (Matrix.of fun j b => v821038 P' (.inl j) b) =
      ψ.mapMatrix (Matrix.of fun j b => v821038 P (.inl j) b) := by
  ext j b
  simp [v821038, hx]

private theorem w392728 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (a : 𝓑.v185394) (g : P.L) :
    v239065 P' a (ψ g) = ψ (v239065 P a g) := by
  rw [v239065, v239065, w910200, w910200, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hpd, w880695 ψ hx, w930582]

private theorem w589093 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (p : MvPolynomial 𝓑.v185394 P.L) :
    MvPolynomial.map ψ (w181392 P p) = w181392 P' (MvPolynomial.map ψ p) := by
  simp only [w181392, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_monomial,
    MvPolynomial.support_map_of_injective _ ψ.injective, MvPolynomial.coeff_map, w392728 ψ hx hpd]

private theorem w400088 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (m : ℕ)
    (p : MvPolynomial 𝓑.v185394 P.L) :
    MvPolynomial.map ψ ((w181392 P)^[m] p) = (w181392 P')^[m] (MvPolynomial.map ψ p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, w589093 ψ hx hpd]

private theorem w644340 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (f : P.L) (m : ℕ) :
    MvPolynomial.map ψ (w593185 P f m) = w593185 P' (ψ f) m := by
  rw [w593185, w593185, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, w400088 ψ hx hpd, MvPolynomial.map_C, map_inv₀, map_natCast]

private theorem w375535 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) (e : ℕ) :
    ψ (v597120 P e) = v597120 P' e := by
  simp [v597120, map_prod, hx]

private theorem w008587 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (e D : ℕ) :
    w470916 P' e D = MvPolynomial.map ψ (w470916 P e D) := by
  rw [w470916, w470916, w167561, w167561, RingHom.map_det, ← w375535 ψ hx, ← w375535 ψ hx,
    ← map_div₀]
  congr 1
  ext i j
  simp [w644340 ψ hx hpd]

end Transport

section w739280
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {ι : Type}
  [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (q : 𝓑.v185394 → v566686 F K)

private theorem w372549 {O : v566686 F K} {f : K} (h : v080867 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [v080867, hf])

private def w808270 : Set P.L :=
  {g | ∃ j f, f ∈ (q j).1 ∧ g = P.x (.inl j) f} ∪ Set.range (algebraMap F P.L)

private def w907827 : Subring P.L := Subring.closure (w808270 P q)

private def w757943 : Subring P.L :=
  Subring.closure (w808270 P q ∪ {((Matrix.of fun j b => v821038 P (.inl j) b).det)⁻¹, (v597120 P 0)⁻¹})

variable {P q}

private theorem w626804 {j : 𝓑.v185394} {f : K} (hf : f ∈ (q j).1) :
    P.x (.inl j) f ∈ w907827 P q :=
  Subring.subset_closure (Or.inl ⟨j, f, hf, rfl⟩)

private theorem w985712 (c : F) : algebraMap F P.L c ∈ w907827 P q :=
  Subring.subset_closure (Or.inr ⟨c, rfl⟩)

private theorem w648878 : w907827 P q ≤ w757943 P q :=
  Subring.closure_mono Set.subset_union_left

private theorem w125167 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) :
    (Matrix.of fun j b => v821038 P (.inl j) b).det ∈ w907827 P q :=
  w879434 _ _ fun j b => w626804 (hs j b)

private theorem w067191 (ht : ∀ j, 𝓑.t ∈ (q j).1) (e : ℕ) : v597120 P e ∈ w907827 P q :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (w626804 (ht j))

private theorem w735109 (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.v185394) :
    ∀ g ∈ w907827 P q, P.pd (.inl j) g ∈ w907827 P q := by
  refine w400073 _ _ ?_
  rintro g (⟨j', f, hf, rfl⟩ | ⟨c, rfl⟩)
  · rw [P.w981607]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact w626804 (hD j f hf)
    · exact zero_mem _
  · rw [Derivation.map_algebraMap]
    exact zero_mem _

private theorem w432523 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.v185394) :
    ∀ g ∈ w757943 P q, P.pd (.inl j) g ∈ w757943 P q := by
  have key : ∀ u ∈ w907827 P q, u⁻¹ ∈ w757943 P q → P.pd (.inl j) u⁻¹ ∈ w757943 P q := by
    intro u hu hu'
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu' 2)) (w648878 (w735109 hD j u hu))
  refine w400073 _ _ ?_
  rintro g (hg | hg)
  · exact w648878 (w735109 hD j g (Subring.subset_closure hg))
  · rcases hg with rfl | rfl
    · exact key _ (w125167 hs) (Subring.subset_closure (Or.inr (Or.inl rfl)))
    · exact key _ (w067191 ht 0) (Subring.subset_closure (Or.inr (Or.inr rfl)))

private theorem w292952 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (a j : 𝓑.v185394) :
    (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j ∈ w757943 P q :=
  w311148 _ _ (fun j b => w648878 (w626804 (hs j b)))
    (Subring.subset_closure (Or.inr (Or.inl rfl))) a j

private theorem w479869 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (a : 𝓑.v185394) {g : P.L} (hg : g ∈ w757943 P q) :
    v239065 P a g ∈ w757943 P q := by
  rw [v239065, w910200]
  exact sum_mem fun j _ => mul_mem (w292952 hs a j) (w432523 hs ht hD j g hg)

private theorem w845211 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {p : MvPolynomial 𝓑.v185394 P.L}
    (hp : p ∈ (MvPolynomial.map (w757943 P q).subtype).range) :
    w181392 P p ∈ (MvPolynomial.map (w757943 P q).subtype).range := by
  have hc := (v467320 _ _).1 hp
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
    (sum_mem fun β _ => ⟨MvPolynomial.monomial β ⟨_, w479869 hs ht hD a (hc β)⟩, ?_⟩)
  rw [MvPolynomial.map_monomial]
  rfl

private theorem w040578 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {g : P.L} (hg : g ∈ w757943 P q) (m : ℕ) :
    w593185 P g m ∈ (MvPolynomial.map (w757943 P q).subtype).range := by
  have hC : ∀ c (hc : c ∈ w757943 P q),
      MvPolynomial.C c ∈ (MvPolynomial.map (σ := 𝓑.v185394) (w757943 P q).subtype).range :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hfac : ((m.factorial : P.L))⁻¹ ∈ w757943 P q := by
    have h : ((m.factorial : P.L))⁻¹ = algebraMap F P.L ((m.factorial : F))⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [h]
    exact w648878 (w985712 _)
  rw [w593185, MvPolynomial.smul_eq_C_mul]
  have w571671 : ∀ n, (w181392 P)^[n] (MvPolynomial.C g) ∈
      (MvPolynomial.map (w757943 P q).subtype).range := by
    intro n
    induction n with
    | zero => exact hC g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact w845211 hs ht hD ih
  exact mul_mem (hC _ hfac) (w571671 m)

private theorem w477478 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (e D : ℕ) :
    w470916 P e D ∈ (MvPolynomial.map (w757943 P q).subtype).range := by
  have hg : v597120 P e / v597120 P 0 ∈ w757943 P q := by
    rw [div_eq_mul_inv]
    exact mul_mem (w648878 (w067191 ht e)) (Subring.subset_closure (Or.inr (Or.inr rfl)))
  exact w879434 _ _ fun i j => w040578 hs ht hD hg _

end w739280

section Agree
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {P' : v499093 𝓑.D (𝓑.v185394 ⊕ ι')}
  {q : 𝓑.v185394 → v566686 F K} {r : ι → v566686 F K} {r' : ι' → v566686 F K}
  {z : v294081 P.L F} {z' : v294081 P'.L F}
  (ψ : P.L →ₐ[F] P'.L)

private theorem w291846 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : w112320 P z (Sum.elim q r)) (hz' : w112320 P' z' (Sum.elim q r')) :
    w907827 P q ≤ w126239 z z' ψ.toRingHom := by
  refine Subring.closure_le.2 ?_
  rintro g (⟨j, f, hf, rfl⟩ | ⟨c, rfl⟩)
  · have h1 := hz.mem (.inl j) f hf
    have h2 := hz'.mem (.inl j) f hf
    refine w433300.2 ⟨h1.1, ?_, ?_⟩
    · simpa [hx] using h2.1
    · simpa [hx, h1.2] using h2.2
  · refine w433300.2 ⟨(hz.const c).1, ?_, ?_⟩
    · simpa using (hz'.const c).1
    · simpa [(hz.const c).2] using (hz'.const c).2

private theorem w131881 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : w112320 P z (Sum.elim q r)) (hz' : w112320 P' z' (Sum.elim q r')) (hN : w342859 𝓑 q)
    (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1) :
    w757943 P q ≤ w126239 z z' ψ.toRingHom := by
  have hb := w291846 ψ hx hz hz'
  refine Subring.closure_le.2 ?_
  rintro g (hg | hg)
  · exact hb (Subring.subset_closure hg)
  · rcases hg with rfl | rfl
    · refine w725358 hz.inv hz'.inv (hb (w125167 hs)) ?_
      rw [w722807 z (Matrix.of fun j b => v821038 P (.inl j) b)
        fun j b => (hz.mem (.inl j) _ (hs j b)).1]
      have he : (Matrix.of fun j b => z.val (Matrix.of (fun j b => v821038 P (.inl j) b) j b)) =
          Matrix.of fun j b => v080867 (q j) (𝓑.s b) := by
        ext j b
        exact (hz.mem (.inl j) _ (hs j b)).2
      rw [he]
      exact hN.2.2
    · refine w725358 hz.inv hz'.inv (hb (w067191 ht 0)) ?_
      have hm : ∀ j, ((0 : ℕ) : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j =>
        z.A.sub_mem (by simp) (hz.mem (.inl j) _ (ht j)).1
      rw [v597120, w427006 z _ hm, Finset.prod_ne_zero_iff]
      intro j _
      rw [Nat.cast_zero, zero_sub, v286949 (hz.mem (.inl j) _ (ht j)).1,
        (hz.mem (.inl j) _ (ht j)).2, neg_ne_zero]
      simpa using hN.2.1 j 0 (Nat.zero_le _)

end Agree

private def w238493 (ι M : Type) : ι ⊕ Empty ↪ ι ⊕ M :=
  Function.Embedding.sumMap (Function.Embedding.refl ι) ⟨Empty.elim, fun a => a.elim⟩

public theorem w363093 : w181281 := by
  intro F K _ _ _ _ 𝓑 q M _ _ x P z P' z' w234977 hD hN hs hsx hz hz' e D β
  obtain ⟨ψ, w727385, w709626, -⟩ := w234977 F K 𝓑.D (𝓑.v185394 ⊕ Empty) (𝓑.v185394 ⊕ M) P P'
    (w238493 𝓑.v185394 M)
  have hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f := fun j f => w727385 (.inl j) f
  have hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g) := fun j g => w709626 (.inl j) g
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j =>
    w372549 (by simpa using hN.2.1 j 0 (Nat.zero_le _))
  have hle := w131881 ψ hx hz hz' hN hs ht
  obtain ⟨H₀, w004413⟩ := w477478 hs ht hD e D (P := P)
  let w652736 : w757943 P q →+* z'.A :=
    (ψ.toRingHom.comp (w757943 P q).subtype).codRestrict z'.A
      fun g => (w433300.1 (hle g.2)).2.1
  let w : M → 𝓑.v185394 → z'.A := fun i a => ⟨v821038 P' (.inr i) a, (hz'.mem (.inr i) _ (hsx i a)).1⟩
  have hP' : w470916 P' e D = MvPolynomial.map z'.A.subtype (MvPolynomial.map w652736 H₀) := by
    rw [w008587 ψ.toRingHom hx hpd, ← w004413, MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hL : w578634 (fun i => v821038 P' (.inr i)) (w470916 P' e D) = MvPolynomial.map z'.A.subtype
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map w652736 H₀)) := by
    rw [hP']
    exact w114309 z'.A.subtype w _
  have hR : w578634 (fun i a => v080867 (x i) (𝓑.s a)) (w953457 z (w470916 P e D)) =
      MvPolynomial.map z'.φ
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map w652736 H₀)) := by
    rw [← w114309 z'.φ w, MvPolynomial.map_map]
    congr 1
    · funext i a
      rw [← v013988]
      exact ((hz'.mem (.inr i) _ (hsx i a)).2).symm
    · ext γ
      rw [w107278, ← w004413, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        RingHom.comp_apply, ← v013988]
      exact ((w433300.1 (hle (H₀.coeff γ).2)).2.2).symm
  rw [hL, hR, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨(SetLike.coe_mem _), v013988 _ _⟩

end w387988.w897473
