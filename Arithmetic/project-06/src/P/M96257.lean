module
public import P.M56476

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893

section w578633
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem w951467 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private theorem w912049 (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private def w132821 (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem w547671 (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (w132821 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [w951467]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, w132821, WittVector.coeff_mk]
  · intro k
    rw [w951467]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem w172772 (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [w547671 x n]
  rw [add_assoc, ← w912049, WittVector.coeff_add_of_disjoint]
  · simp only [w951467, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (w132821 n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, w132821, WittVector.coeff_mk, zero_add]
  · intro k
    rw [w951467]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem w861545 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := w912049 (w132821 n a) (w132821 n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (w132821 n a + w132821 n b) := by
    conv_lhs => rw [w547671 a n, w547671 b n]
    rw [hV]; ring
  rw [e, w172772, WittVector.add_coeff_zero, w132821, w132821,
    WittVector.coeff_mk, WittVector.coeff_mk, zero_add]
  ring

private theorem w645303 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [w951467, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem w581421 (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [w951467, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

variable [CharP R p]

private theorem w597890 (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := w547671 g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [w951467]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * w132821 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (w132821 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, w132821,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

end w578633

section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

private theorem w559946 (P : v129527 S fun _ : ι => m + 1) : w652623 p m 0 P :=
  fun _ _ => Nat.zero_le _

private theorem w652623.mono {e e' : ℕ} {P : v129527 S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : w652623 p m e P) : w652623 p m e' P :=
  fun a ha => h.trans (hP a ha)

private theorem w787324 (e : ℕ) : w652623 p m e (0 : v129527 S fun _ : ι => m + 1) := by
  simp [w652623]

private theorem w652623.add {e : ℕ} {P Q : v129527 S fun _ : ι => m + 1} (hP : w652623 p m e P)
    (hQ : w652623 p m e Q) : w652623 p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

private theorem w652623.mul {e e' : ℕ} {P Q : v129527 S fun _ : ι => m + 1} (hP : w652623 p m e P)
    (hQ : w652623 p m e' Q) : w652623 p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private theorem w652623.pow {e : ℕ} {P : v129527 S fun _ : ι => m + 1} (hP : w652623 p m e P) (n : ℕ) :
    w652623 p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using w559946 (p := p) (1 : v129527 S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

private theorem w652623.v731108 {e : ℕ} (Q : v129527 S fun _ : ι => m + 1) {P : v129527 S fun _ : ι => m + 1}
    (hP : w652623 p m e P) : w652623 p m e (Q * P) := by
  simpa using (w559946 (p := p) Q).mul hP

private theorem w652623.v229617 {e : ℕ} {P : v129527 S fun _ : ι => m + 1} (hP : w652623 p m e P)
    (Q : v129527 S fun _ : ι => m + 1) : w652623 p m e (P * Q) := by
  simpa using hP.mul (w559946 (p := p) Q)

private theorem w952990 {α : Type} {e : ℕ} (s : Finset α) (f : α → v129527 S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, w652623 p m e (f i)) : w652623 p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w787324 (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w516862 (v : v973332 fun _ : ι => m + 1) :
    w652623 p m (w724118 p m v.1.2) (X v : v129527 S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]

variable (p m) in
private def v563462 : (v129527 S fun _ : ι => m + 1) →ₐ[S] Polynomial (v129527 S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ w724118 p m v.1.2

private theorem w868586 (u : v973332 (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    v563462 p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => w724118 p m v.1.2) u := by
  rw [v563462, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

private theorem w179873 (P : v129527 S fun _ : ι => m + 1) (d : ℕ) :
    (v563462 p m P).coeff d = weightedHomogeneousComponent (fun v => w724118 p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [w868586, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]

private theorem w575566 (e : ℕ) (P : v129527 S fun _ : ι => m + 1) :
    w652623 p m e P ↔ (Polynomial.X : Polynomial (v129527 S fun _ : ι => m + 1)) ^ e ∣ v563462 p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [w179873]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra w713276
      exact absurd (h a (mem_support_iff.2 (by simpa using w713276))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : v129527 S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)

end Weights

section Taylor
private theorem w131649 {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs

end Taylor

section Main

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]

private def v494048 (c : ℕ) (h : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ i, w652623 p m (c * p ^ i) (h.coeff i)

private theorem w984179 (c : ℕ) (h : WittVector p (v129527 S fun _ : κ => m + 1)) :
    v494048 c h ↔ ∃ g, WittVector.map (v563462 p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (w575566 _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, w597890, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [w575566]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, w597890, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _

private theorem v494048.add {c : ℕ} {a b : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v494048 c a)
    (hb : v494048 c b) : v494048 c (a + b) := by
  obtain ⟨g, hg⟩ := (w984179 c a).1 ha
  obtain ⟨g', hg'⟩ := (w984179 c b).1 hb
  exact (w984179 c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩

private theorem v494048.v731108 {c : ℕ} {a : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v494048 c a)
    (y : WittVector p (v129527 S fun _ : κ => m + 1)) : v494048 c (y * a) := by
  obtain ⟨g, hg⟩ := (w984179 c a).1 ha
  exact (w984179 c _).2 ⟨WittVector.map (v563462 p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩

private theorem v494048.mul {c d : ℕ} {a b : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v494048 c a)
    (hb : v494048 d b) : v494048 (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (w984179 c a).1 ha
  obtain ⟨g', hg'⟩ := (w984179 d b).1 hb
  refine (w984179 _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring

omit [CharP S p] hp in
private theorem w285116 {c n : ℕ} {x : WittVector p (v129527 S fun _ : κ => m + 1)}
    (h : ∀ i < n, w652623 p m (c * p ^ i) (x.coeff i)) : v494048 c (WittVector.init n x) := by
  intro i
  rw [w951467]
  split_ifs with hi
  · exact h i hi
  · exact w787324 _

omit [CharP S p] hp in
private theorem w295917 {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ w724118 p m i := by
  rw [w724118, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [CharP S p] hp in
private theorem w398160 (n : ℕ) : w724118 p m n = (m + 1 - n) * p ^ n := by
  rw [w724118, mul_comm]

omit [CharP S p] hp in
private theorem w358960 {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ w724118 p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (w295917 (n := j - 1) (by omega))

omit [CharP S p] in
private theorem w428550 {j : ℕ} (hj : j ≤ m) :
    w724118 p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, w724118, mul_comm]
  omega

omit [CharP S p] in
private theorem w247280 {j : ℕ} (hj : j ≤ m) :
    w724118 p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (w428550 hj).trans (Nat.mul_le_mul_right _ (by omega))

variable (p m S κ) in
private def w888535 : Ideal (WittVector p (v129527 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ i, w652623 p m (w724118 p m i) (h.coeff i)}
  add_mem' {a b} ha hb n := by
    rw [w645303]
    have hs := (w285116 (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (w295917 (n := n) (by omega))).add
      (w285116 (c := m + 1 - n) (n := n + 1) (x := b)
        fun i hi => (hb i).mono (w295917 (n := n) (by omega)))
    exact (hs n).mono (w398160 n).le
  zero_mem' n := by rw [WittVector.zero_coeff]; exact w787324 _
  smul_mem' y a ha n := by
    rw [smul_eq_mul, w581421]
    have hs := (w285116 (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (w295917 (n := n) (by omega))).v731108
        (WittVector.init (n + 1) y)
    exact (hs n).mono (w398160 n).le

private theorem w750702 {a : WittVector p (v129527 S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, w652623 p m (w724118 p m j + 1) (a.coeff j)) : a ∈ w888535 p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [w398160, show m + 1 - i = 0 by omega, zero_mul]; exact w559946 _

private theorem w357934 {a b : WittVector p (v129527 S fun _ : κ => m + 1)}
    (ha : a ∈ w888535 p m S κ) (hb : b ∈ w888535 p m S κ) {j : ℕ} (hj : j ≤ m) :
    w652623 p m (w724118 p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => w358960 (p := p) (m := m) hi
  have hs := (w285116 (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (w285116 fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (w428550 hj)

private theorem w517834 {a b : WittVector p (v129527 S fun _ : κ => m + 1)}
    (ha : a ∈ w888535 p m S κ) (hb : b ∈ w888535 p m S κ) {j : ℕ} (hj : j ≤ m) :
    w652623 p m (w724118 p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [w861545, add_sub_cancel_left]
  exact w357934 ha hb hj

variable (p m S κ) in
private def w600073 : Ideal (WittVector p (v129527 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ j ≤ m, w652623 p m (w724118 p m j + 1) (h.coeff j)}
  add_mem' {a b} ha hb j hj := by
    rw [w861545]
    exact ((ha j hj).add (hb j hj)).add (w357934 (w750702 ha) (w750702 hb) hj)
  zero_mem' j _ := by rw [WittVector.zero_coeff]; exact w787324 _
  smul_mem' y a ha j hj := by
    have ha' := w750702 ha
    rw [smul_eq_mul, w547671 a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
      WittVector.iterate_verschiebung_mul_left, w172772, WittVector.mul_coeff_zero]
    have hl := fun i (hi : i < j) => w358960 (p := p) (m := m) hi
    have hs := (w285116 (c := m + 2 - j) (n := j) (x := a)
      fun i hi => (ha' i).mono (hl i hi)).v731108 y
    refine ((hs j).mono (w428550 hj)).add (w652623.v229617 ?_ _)
    simpa [w132821] using ha j hj

private theorem w885812 (A : WittVector p (v129527 S fun _ : κ => m + 1))
    {δ : WittVector p (v129527 S fun _ : κ => m + 1)} (hδ : δ ∈ w888535 p m S κ) {j : ℕ} (hj : j ≤ m) :
    w652623 p m (w724118 p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (w132821 1 A) * δ := by
    rw [← add_mul, ← w547671]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [w951467]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := w517834 ((w888535 p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((w888535 p m S κ).mul_mem_left (WittVector.verschiebung^[1] (w132821 1 A)) hδ) hj
  rw [← hA, hT, w597890] at h1
  have h2 : w652623 p m (w724118 p m j + 1)
      ((WittVector.verschiebung^[1] (w132821 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact w787324 _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, w581421]
      have hF : v494048 (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine w285116 fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [w398160, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.v731108 (WittVector.init (j' + 1) (w132821 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [w398160, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        add_mul, one_mul]
      omega
  convert h1.add h2 using 1
  ring

private theorem w762756 {a b : WittVector p (v129527 S fun _ : κ => m + 1)}
    (ha : a ∈ w888535 p m S κ) (hb : b ∈ w888535 p m S κ) : a * b ∈ w600073 p m S κ := by
  intro j hj
  rw [w581421]
  have hs := (w285116 (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (w295917 (n := j) (by omega))).mul
    (w285116 (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (w295917 (n := j) (by omega)))
  exact (hs j).mono (w247280 hj)

private theorem w872973 {α : Type} (s : Finset α)
    (u : α → WittVector p (v129527 S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ w888535 p m S κ) {j : ℕ} (hj : j ≤ m) :
    w652623 p m (w724118 p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w787324 (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := w517834 (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring

end Main

theorem w534103 : w573378 := by
  intro p _ m S ι κ _ _ _ _ x J
  have w300118 : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      v957874 p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * w317477 p (fun _ : κ => m + 1) S k ∈
        w888535 p m S κ := by
      intro k i
      rw [w597890]
      simp only [w317477, WittVector.coeff_mk]
      split_ifs with hi
      · exact w652623.v731108 _ (w516862 (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact w787324 _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * w317477 p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [w597890]; simp [w317477, WittVector.coeff_mk, hjm, map_pow]
    rw [w300118, ← Finset.sum_congr rfl fun k _ => hc k]
    exact w872973 _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (v129527 S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ w888535 p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : w652623 p m (w724118 p m i') (v957874 p m J (X ⟨(l, i'), hi⟩)) := by
          rw [w300118]
          exact w952990 _ _ fun k _ => w652623.v731108 _ (w516862 (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [w398160, show m + 1 - i' = 0 by omega, zero_mul]; exact w559946 _
    have w038371 : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have w000881 : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := w131649 (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (w888535 p m S κ) hδ (f i)
    rw [← w038371] at hT
    simp only [w000881] at hT
    have w944431 := Ideal.mul_le.2 (fun a ha b hb => w762756 ha hb) hT
    set A : ι → WittVector p (v129527 S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with w948971
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with w730890
    have w105017 : ∑ l, A l * δ l ∈ w888535 p m S κ :=
      Ideal.sum_mem _ fun l _ => (w888535 p m S κ).mul_mem_left _ (hδ l)
    have n1 := w517834 w105017 (w750702 w944431) hjm
    have w570428 := w944431 j hjm
    have w074350 := w872973 Finset.univ (fun l => A l * δ l)
      (fun l => (w888535 p m S κ).mul_mem_left _ (hδ l)) hjm
    have w809400 := fun l => w885812 (A l) (hδ l) hjm
    have w888237 := fun l => w652623.v731108 ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        v957874 p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * v957874 p m J (X ⟨(l, j), hj⟩) := by
      rw [w300118]
      simp only [w300118, w948971, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [w730890]; ring
    rw [hD, hfin]
    convert (((n1.add w570428).add w074350).add (w952990 Finset.univ _ fun l _ => w809400 l)).add
      (w952990 Finset.univ _ fun l _ => w888237 l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring

end w439130.V.v817492
