module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

private theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w075495 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem w832720 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x y : Fin (r + 1) → A) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval (Sum.elim (fun l => f (x l)) fun l => f (y l)) p = f (aeval (Sum.elim x y) p) := by
  have : (Sum.elim (fun l => f (x l)) fun l => f (y l)) = fun s => f (Sum.elim x y s) := by
    funext s; cases s <;> rfl
  rw [this, w075495]

private theorem w936188 (D : Derivation k L L) (x : Fin (r + 1) → L) (p : MvPolynomial (Fin (r + 1)) k) :
    D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem w969213 {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation k L L) : w439130.w408040.v732650 ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← w936188, h i, map_zero]⟩⟩

theorem w810767 {E : Type} [CommRing E] (q : MvPolynomial (Fin (r + 1)) E) (b : Fin (r + 1)) (N : ℕ)
    (hN : q.totalDegree ≤ N) : ∃ p : MvPolynomial (Fin (r + 1)) E, p.IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x b = 1 → aeval x p = aeval x q := by
  classical
  refine ⟨∑ j ∈ Finset.range (q.totalDegree + 1), X b ^ (N - j) * homogeneousComponent j q, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have w525050 : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
    have := ((isHomogeneous_X E b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
    rwa [one_mul, Nat.sub_add_cancel w525050] at this
  · intro R _ _ x hx
    conv_rhs => rw [← sum_homogeneousComponent q]
    simp [map_sum, hx]

namespace w473788

theorem v294081.w627354 (P : ω.v294081 L) : P.v753664 P.1.rep := ⟨P.1.rep_nonzero, P.1.mk_rep⟩
theorem v294081.v753664.v915263 {P : ω.v294081 L} {x} (h : P.v753664 x) : x ≠ 0 := h.1
theorem v294081.v753664.smul {P : ω.v294081 L} {x} (h : P.v753664 x) {u : L} (hu : u ≠ 0) : P.v753664 (u • x) := by
  obtain ⟨hx, hP⟩ := h
  refine ⟨smul_ne_zero hu hx, ?_⟩
  rw [← hP]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).2 ⟨u, rfl⟩
theorem v294081.v753664.w317189 {P : ω.v294081 L} {x y} (h : P.v753664 x) (h' : P.v753664 y) : ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨hx, hP⟩ := h
  obtain ⟨hy, hQ⟩ := h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L y x hy hx).1 (hQ.trans hP.symm)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy (by rw [← ha, zero_smul])
theorem v294081.v753664.ext {P Q : ω.v294081 L} {x} (h : P.v753664 x) (h' : Q.v753664 x) : P = Q :=
  Subtype.ext (h.2.symm.trans h'.2)
theorem v294081.v753664.v283658 {P : ω.v294081 L} {x} (h : P.v753664 x) : w728480 ω.Λ x := by
  obtain ⟨u, hu, hx⟩ := v294081.v753664.w317189 (v294081.w627354 P) h
  obtain ⟨o, ho, h0⟩ := P.2.2
  exact ⟨o, ho, by rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hu h0⟩
omit [Algebra k E] in
private theorem w321208 [Algebra E L] {P : ω.v294081 L} {x} (h : P.v753664 x)
    {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := v294081.v753664.w317189 h (v294081.w627354 P)
  rw [hx, w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem v294081.v753664.v754373 (hρ : v178736 ρ) {P : ω.v294081 L} {x} (h : P.v753664 x) (i : ι) :
    aeval x (ρ i) = 0 := by
  obtain ⟨e, he⟩ := hρ i
  exact (w321208 h he).1 (P.2.1 i)
theorem v294081.w345183 (hρ : v178736 ρ) {x : Fin (r + 1) → L} (h : ∀ i, aeval x (ρ i) = 0)
    (hx : w728480 ω.Λ x) : ∃ P : ω.v294081 L, P.v753664 x := by
  have hx0 : x ≠ 0 := by
    obtain ⟨o, -, ho⟩ := hx
    exact fun h0 => ho (by simp [h0])
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L (Projectivization.mk L x hx0).rep x
    (Projectivization.mk L x hx0).rep_nonzero hx0).1 (Projectivization.mk L x hx0).mk_rep
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Projectivization.mk L x hx0).rep_nonzero (by rw [← ha, zero_smul])
  refine ⟨⟨Projectivization.mk L x hx0, fun i => ?_, ?_⟩, hx0, rfl⟩
  · obtain ⟨e, he⟩ := hρ i
    rw [← ha, w465852 he, h i, mul_zero]
  · obtain ⟨o, ho, h0⟩ := hx
    exact ⟨o, ho, by rw [← ha, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha0 h0⟩
theorem v294081.w940428 (hρ : v178736 ρ) (P : ω.v294081 L) : ∃ o x, ω.w402805 o x ∧ P.v753664 x := by
  obtain ⟨o, ho, h0⟩ := P.2.2
  have h := v294081.v753664.smul (v294081.w627354 P) (inv_ne_zero h0)
  exact ⟨o, _, ⟨ho, by simp [h0], v294081.v753664.v754373 hρ h⟩, h⟩
omit [Algebra k E] in
theorem v294081.v753664.w660725 [Algebra E L] {σ : ι' → MvPolynomial (Fin (r + 1)) E} (hσ : v178736 σ)
    {P : ω.v294081 L} {x} (h : P.v753664 x) : P.w662836 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => w321208 h (hσ i).choose_spec

private theorem w396686 (hρ : v178736 ρ) {o} {x y : Fin (r + 1) → L} (ho : ω.w402805 o x)
    {u : L} (hu : u ≠ 0) (hy : y = u • x) {b} (hb : y b ≠ 0) (a : Fin ω.g) (D : Derivation k L L) :
    ω.v080867 a o x D = w398704 ω.M (ω.c a b) (ω.Λ b) b y (fun l => D (y l)) := by
  subst hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ho.2.1
    simp at this
  have hy : ∀ i, aeval (u • x) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [w465852 he, ho.2.2 i, mul_zero]
  have hyI : w728480 ω.Λ (u • x) := ⟨o, ho.1, by simp [ho.2.1, hu]⟩
  have hyo : (u • x) o ≠ 0 := by simp [ho.2.1, hu]
  rw [ω.glue L (u • x) _ (w969213 (smul_ne_zero hu hx0) hy D) hyI a b o hb hyo]
  have w062432 := ω.w049674 L x ho.2.2 ⟨o, ho.1, by simp [ho.2.1]⟩ a o (by simp [ho.2.1])
  have hc : ∀ l, aeval (u • x) (ω.c a o l) = u ^ ω.M * aeval x (ω.c a o l) := fun l =>
    w465852 (ω.homogeneous a o l) u x
  simp only [w398704, ho.1, Finset.notMem_empty, ite_false, mul_one, ho.2.1, one_pow, div_one] at w062432
  simp only [w398704, w473788.v080867, ho.1, Finset.notMem_empty, ite_false, mul_one, hc, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ho.2.1]
  rw [eq_div_iff (pow_ne_zero _ hu)]
  have key : ∀ l, u ^ ω.M * aeval x (ω.c a o l) * (u * D (x l) + x l * D u) =
      u ^ (ω.M + 1) * (aeval x (ω.c a o l) * D (x l)) + u ^ ω.M * D u * (aeval x (ω.c a o l) * x l) :=
    fun l => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, w062432, mul_zero, add_zero]
  ring

theorem w266083 (hρ : v178736 ρ) {P : ω.v294081 L} {x y o o'} (hx : P.v753664 x) (hy : P.v753664 y)
    (ho : ω.w402805 o x) (ho' : ω.w402805 o' y) (a : Fin ω.g) (D : Derivation k L L) :
    ω.v080867 a o x D = ω.v080867 a o' y D := by
  obtain ⟨u, hu, hyx⟩ := v294081.v753664.w317189 hx hy
  rw [w396686 hρ ho hu hyx (by rw [ho'.2.1]; exact one_ne_zero)]
  simp [w398704, w473788.v080867, ho'.1, ho'.2.1]

theorem w741879 (hρ : v178736 ρ) {o} {x : Fin (r + 1) → L} (ho : ω.w402805 o x) {b} (hb : x b ≠ 0)
    (a : Fin ω.g) (D : Derivation k L L) : ω.v080867 a o x D =
      ∑ l, aeval (fun j => x j / x b) (ω.c a b l) *
        (if l ∈ ω.Λ b then D (x l / x b) / (x l / x b) else D (x l / x b)) := by
  rw [w396686 hρ ho (inv_ne_zero hb) (y := fun j => x j / x b) (b := b)
    (funext fun j => by simp [div_eq_inv_mul]) (by simp [hb])]
  simp only [w398704, div_self hb, one_pow, div_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

def v294081.w440010 (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.v294081 K) (p : ω.v294081 L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

omit [Algebra k E] in
theorem v294081.w486827 [Algebra E K] [Algebra E L] {P : ω.v294081 K} {p : ω.v294081 L} {ξ x b} (hP : P.v753664 ξ)
    (hp : p.v753664 x) (hξ : ξ b = 1) (hx : x b = 1) :
    P.w440010 E p ↔ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  constructor
  · intro h q hq
    obtain ⟨q', hq', w000881⟩ := w810767 q b _ le_rfl
    rw [← w000881 L x hx]
    refine (w321208 hp hq').1 (h q' _ hq' ((w321208 hP hq').2 ?_))
    rw [w000881 K ξ hξ, hq]
  · intro h q e hq h0
    exact (w321208 hp hq).2 (h q ((w321208 hP hq).1 h0))

omit [Algebra k E] in
theorem v294081.w440010.v915263 [Algebra E K] [Algebra E L] {P : ω.v294081 K} {p : ω.v294081 L} {ξ x b}
    (h : P.w440010 E p) (hP : P.v753664 ξ) (hp : p.v753664 x) (hx : x b ≠ 0) : ξ b ≠ 0 := by
  intro hξ
  have := (w321208 hp (isHomogeneous_X E b)).1
    (h (X b) 1 (isHomogeneous_X E b) ((w321208 hP (isHomogeneous_X E b)).2 (by simp [hξ])))
  exact hx (by simpa using this)

theorem v294081.w640876 (hρ : v178736 ρ) (f : L →ₐ[k] L') {P : ω.v294081 L} {x} (h : P.v753664 x) :
    ∃ Q : ω.v294081 L', Q.v753664 fun l => f (x l) := by
  refine v294081.w345183 hρ (fun i => ?_) ?_
  · rw [w075495, v294081.v753664.v754373 hρ h i, map_zero]
  · obtain ⟨o, ho, h0⟩ := v294081.v753664.v283658 h
    exact ⟨o, ho, (map_ne_zero f).2 h0⟩

def v294081.w667821 (hρ : v178736 ρ) (P : ω.v294081 L) : Fin (r + 1) :=
  Classical.choose (v294081.w940428 hρ P)

def v294081.w045366 (hρ : v178736 ρ) (P : ω.v294081 L) :
    Fin (r + 1) → L :=
  Classical.choose (Classical.choose_spec (v294081.w940428 hρ P))

theorem v294081.w452371 (hρ : v178736 ρ) (P : ω.v294081 L) :
    ω.w402805 (P.w667821 hρ) (P.w045366 hρ) ∧ P.v753664 (P.w045366 hρ) :=
  Classical.choose_spec (Classical.choose_spec (v294081.w940428 hρ P))

namespace w606158
variable (G : ω.w606158) (hρ : v178736 ρ)

def w865118 (hρ : v178736 ρ) (f : L →ₐ[k] L') (P : G.v294081 L) : G.v294081 L' :=
  Classical.choose (v294081.w640876 hρ f (v294081.w627354 P))

theorem w526016 (hρ : v178736 ρ) (f : L →ₐ[k] L') {P : G.v294081 L} {x} (h : P.v753664 x) :
    (w865118 G hρ f P).v753664 fun l => f (x l) := by
  obtain ⟨u, hu, rfl⟩ := v294081.v753664.w317189 (v294081.w627354 P) h
  have := v294081.v753664.smul (Classical.choose_spec (v294081.w640876 hρ f (v294081.w627354 P)))
    ((map_ne_zero f).2 hu)
  have w990265 : (fun l => f ((u • P.1.rep) l)) = f u • fun l => f (P.1.rep l) := by
    funext l
    simp
  rw [w990265]
  exact this

theorem w018112 (hρ : v178736 ρ) (f : L →ₐ[k] L') (P Q : G.v294081 L) :
    w865118 G hρ f (P - Q) = w865118 G hρ f P - w865118 G hρ f Q := by
  obtain ⟨j, l, hjl⟩ := G.complete L P Q _ _ (v294081.w627354 P) (v294081.w627354 Q)
  have h1 := w526016 G hρ f (G.sound L P Q _ _ (v294081.w627354 P) (v294081.w627354 Q) j l hjl)
  have w713276 : aeval (Sum.elim (fun l => f (P.1.rep l)) fun l => f (Q.1.rep l)) (G.law j l) ≠ 0 := by
    rw [w832720]
    exact (map_ne_zero f).2 hjl
  have h2 := G.sound L' (w865118 G hρ f P) (w865118 G hρ f Q) _ _ (w526016 G hρ f (v294081.w627354 P))
    (w526016 G hρ f (v294081.w627354 Q)) j l w713276
  simp only [w832720] at h2
  exact v294081.v753664.ext h1 h2


def map (hρ : v178736 ρ) (f : L →ₐ[k] L') : G.v294081 L →+ G.v294081 L' :=
  AddMonoidHom.ofMapSub (G.w865118 hρ f) (G.w018112 hρ f)
theorem w508735 (f : L →ₐ[k] L') {P : G.v294081 L} {x} (h : P.v753664 x) : (G.map hρ f P).v753664 fun l => f (x l) :=
  w526016 G hρ f h
theorem v708928 (f : L →ₐ[k] L') (f' : L' →ₐ[k] L'') (P : G.v294081 L) :
    G.map hρ f' (G.map hρ f P) = G.map hρ (f'.comp f) P :=
  v294081.v753664.ext (w508735 G hρ f' (w508735 G hρ f (v294081.w627354 P))) (w508735 G hρ (f'.comp f) (v294081.w627354 P))
theorem v439727 (f : L →ₐ[k] L') : Function.Injective (G.map hρ f) := by
  intro P Q hPQ
  have hinj : Function.Injective f := f.toRingHom.injective
  have h1 := w508735 G hρ f (v294081.w627354 P)
  have h2 := w508735 G hρ f (v294081.w627354 Q)
  rw [hPQ] at h1
  obtain ⟨u, hu, hu'⟩ := v294081.v753664.w317189 h2 h1
  obtain ⟨o, -, ho⟩ := v294081.v753664.v283658 (v294081.w627354 Q)
  have hfo : f (Q.1.rep o) ≠ 0 := (map_ne_zero f).2 ho
  have hc : P.1.rep = (P.1.rep o / Q.1.rep o) • Q.1.rep := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul]
    apply hinj
    have e1 := congrFun hu' l
    have e2 := congrFun hu' o
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hfo]
  have hc0 : P.1.rep o / Q.1.rep o ≠ 0 := fun h0 => P.1.rep_nonzero (by rw [hc, h0, zero_smul])
  exact v294081.v753664.ext (by rw [← hc]; exact v294081.w627354 P) (v294081.v753664.smul (v294081.w627354 Q) hc0)
theorem v467320 (f : L →ₐ[k] L') {P : G.v294081 L'} {x b} (h : P.v753664 x) (hb : x b = 1) :
    P ∈ (G.map hρ f).range ↔ ∀ l, x l ∈ f.range := by
  have hinj : Function.Injective f := f.toRingHom.injective
  constructor
  · rintro ⟨Q, rfl⟩ l
    obtain ⟨u, hu, hx⟩ := v294081.v753664.w317189 (w508735 G hρ f (v294081.w627354 Q)) h
    have e1 := congrFun hx l
    have e2 := congrFun hx b
    simp only [Pi.smul_apply, smul_eq_mul, hb] at e1 e2
    have hfb : f (Q.1.rep b) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e2
      exact one_ne_zero e2
    refine ⟨Q.1.rep l / Q.1.rep b, ?_⟩
    change f (Q.1.rep l / Q.1.rep b) = x l
    rw [map_div₀, e1, div_eq_iff hfb]
    linear_combination (f (Q.1.rep l)) * e2
  · intro hr
    choose w hw using hr
    have hxw : (fun l => f (w l)) = x := funext hw
    obtain ⟨Q, hQ⟩ := v294081.w345183 (ω := ω) hρ (x := w)
      (fun i => hinj (by rw [← w075495, hxw, v294081.v753664.v754373 hρ h i, map_zero]))
      (by
        obtain ⟨o, ho, h0⟩ := v294081.v753664.v283658 h
        exact ⟨o, ho, fun h1 => h0 (by rw [← hw o, h1, map_zero])⟩)
    exact ⟨Q, v294081.v753664.ext (w508735 G hρ f hQ) (by rw [hxw]; exact h)⟩

def v489398 (hρ : v178736 ρ) (a : Fin ω.g) (D : Derivation k L L) : G.v294081 L →+ L :=
  AddMonoidHom.ofMapSub (fun P => ω.v080867 a (P.w667821 hρ) (P.w045366 hρ) D) fun P Q =>
    G.invariant L P Q _ _ _ _ _ _ (P.w452371 hρ).2 (Q.w452371 hρ).2
      ((P - Q).w452371 hρ).2 (P.w452371 hρ).1 (Q.w452371 hρ).1
      ((P - Q).w452371 hρ).1 a D
theorem w326862 (a : Fin ω.g) (D : Derivation k L L) {P : G.v294081 L} {o x} (h : P.v753664 x) (ho : ω.w402805 o x) :
    G.v489398 hρ a D P = ω.v080867 a o x D :=
  w266083 hρ (P.w452371 hρ).2 h (P.w452371 hρ).1 ho a D
theorem w096168 (f : L →ₐ[k] L') (a : Fin ω.g) (D : Derivation k L L) (D' : Derivation k L' L')
    (h : ∀ t, D' (f t) = f (D t)) (P : G.v294081 L) : G.v489398 hρ a D' (G.map hρ f P) = f (G.v489398 hρ a D P) := by
  obtain ⟨o, x, ho, hx⟩ := v294081.w940428 hρ P
  have hfo : ω.w402805 o fun l => f (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [w075495, ho.2.2 i, map_zero]⟩
  rw [w326862 G hρ a D' (w508735 G hρ f hx) hfo, w326862 G hρ a D hx ho]
  simp only [w473788.v080867, h, w075495, map_sum, map_mul]

theorem w518514 {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] K) (hi : Function.Injective i)
    (φ : A →ₐ[k] L) {P Q : G.v294081 K} {p q : G.v294081 L} (x y : Fin (r + 1) → A) (hP : P.v753664 fun l => i (x l))
    (hQ : Q.v753664 fun l => i (y l)) (hp : p.v753664 fun l => φ (x l)) (hq : q.v753664 fun l => φ (y l)) :
    ∃ z : Fin (r + 1) → A, (P - Q).v753664 (fun l => i (z l)) ∧ (p - q).v753664 fun l => φ (z l) := by
  obtain ⟨j, l, hjl⟩ := G.complete L p q _ _ hp hq
  refine ⟨fun l => aeval (Sum.elim x y) (G.law j l), ?_, ?_⟩
  · have w713276 : aeval (Sum.elim (fun l => i (x l)) fun l => i (y l)) (G.law j l) ≠ 0 := by
      rw [w832720]
      intro h0
      apply hjl
      rw [w832720, (map_eq_zero_iff i hi).1 h0, map_zero]
    have := G.sound K P Q _ _ hP hQ j l w713276
    simp only [w832720] at this
    exact this
  · have := G.sound L p q _ _ hp hq j l hjl
    simp only [w832720] at this
    exact this

private theorem w420331 {T : Type} [CommRing T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (t : Fin (r + 1) → T) (c : Fin (r + 1) → E) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := w075495 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have w990265 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [w990265, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem w487056 [Algebra E K] [Algebra E L] [IsScalarTower k E K] [IsScalarTower k E L] {P : G.v294081 K}
    {p : G.v294081 L} (h : P.w440010 E p) (c : G.v294081 E) :
    (P - G.map hρ (IsScalarTower.toAlgHom k E K) c).w440010 E (p - G.map hρ (IsScalarTower.toAlgHom k E L) c) := by
  have w982931 := w508735 G hρ (IsScalarTower.toAlgHom k E K) (v294081.w627354 c)
  have w916902 := w508735 G hρ (IsScalarTower.toAlgHom k E L) (v294081.w627354 c)
  obtain ⟨b, x, ⟨-, hxb, -⟩, hpx⟩ := v294081.w940428 hρ p
  have hPb : P.1.rep b ≠ 0 :=
    v294081.w440010.v915263 h (v294081.w627354 P) hpx (by rw [hxb]; exact one_ne_zero)
  have w704338 : P.v753664 ((P.1.rep b)⁻¹ • P.1.rep) := v294081.v753664.smul (v294081.w627354 P) (inv_ne_zero hPb)
  have hS := (v294081.w486827 w704338 hpx (by simp [hPb]) hxb).1 h
  obtain ⟨j, w702372, hjl⟩ := G.complete L p _ _ _ hpx w916902
  have w713276 : aeval (Sum.elim ((P.1.rep b)⁻¹ • P.1.rep)
      fun m => IsScalarTower.toAlgHom k E K (c.1.rep m)) (G.law j w702372) ≠ 0 := by
    rw [← w420331]
    intro h0
    exact hjl (by rw [← w420331]; exact hS _ h0)
  have hPz := G.sound K P _ _ _ w704338 w982931 j w702372 w713276
  have hpz := G.sound L p _ _ _ hpx w916902 j w702372 hjl
  intro q e hq h0
  have w918091 := (w321208 hPz hq).1 h0
  refine (w321208 hpz hq).2 ?_
  have := hS (bind₁ (fun l => (aeval (Sum.elim X fun m => C (c.1.rep m)) (G.law j l) :
    MvPolynomial (Fin (r + 1)) E)) q) (by rw [aeval_bind₁]; simpa only [w420331] using w918091)
  rw [aeval_bind₁] at this
  simpa only [w420331] using this

end w606158
end w473788
end w387988.w430892
