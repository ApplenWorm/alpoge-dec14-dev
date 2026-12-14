import P.M72512
import P.M62833
import P.M23272

noncomputable section
namespace w439130.w078010.w549697
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

structure w362898 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) : Prop where
  mono : Monotone Φ
  one : (1 : S) ∈ Φ 0
  mul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)

def w265480 (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) (ω : (v973332 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

section w265480
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (v973332 fun _ : κ => m + 1) → ℤ}

theorem w265480.v665726 (γ : ℤ) : w265480 p m Φ ω γ 0 := by
  intro j _ I
  simp

theorem w265480.mono (hΦ : w362898 Φ) {γ γ' : ℤ} (h : γ' ≤ γ) {a} (ha : w265480 p m Φ ω γ a) :
    w265480 p m Φ ω γ' a := by
  intro j hj I
  refine hΦ.mono ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

theorem w265480.add [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {γ : ℤ} {a b}
    (ha : w265480 p m Φ ω γ a) (hb : w265480 p m Φ ω γ b) : w265480 p m Φ ω γ (a + b) ∧ w265480 p m Φ ω γ (-a) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).1 γ a b ha hb

theorem w265480.mul [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {γ γ' : ℤ} {a b}
    (ha : w265480 p m Φ ω γ a) (hb : w265480 p m Φ ω γ' b) : w265480 p m Φ ω (γ + γ') (a * b) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.1 γ γ' a b ha hb

theorem w265480.v121055 [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {γ : ℤ} {a b}
    (ha : w265480 p m Φ ω γ a) (hb : w265480 p m Φ ω γ b) : w265480 p m Φ ω γ (a - b) := by
  rw [sub_eq_add_neg]
  exact (w265480.add hSub hΦ ha (w265480.add hSub hΦ hb hb).2).1

theorem w265480.v078602 [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {γ : ℤ} {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, w265480 p m Φ ω γ (f i)) : w265480 p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w265480.v665726 γ : w265480 p m Φ ω γ 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w265480.add hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem w265480.v122109 (hΦ : w362898 Φ) :
    w265480 p m Φ ω 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using hΦ.one
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos (p := p) (R := v129527 S fun _ : κ => m + 1) (hn := hj0),
        MvPolynomial.coeff_zero]
    exact zero_mem _

theorem w265480.v227210 [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {ι : Type}
    (s : Finset ι) (g : ι → ℤ) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, w265480 p m Φ ω (g i) (f i)) : w265480 p m Φ ω (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w265480.v122109 hΦ : w265480 p m Φ ω 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w265480.mul hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w265480.pow [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {γ : ℤ} {a}
    (ha : w265480 p m Φ ω γ a) (n : ℕ) : w265480 p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using (w265480.v122109 hΦ : w265480 p m Φ ω 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)))
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [e]
    exact w265480.mul hSub hΦ ih ha

theorem w265480.v629719 {γ : ℤ} (s : WittVector p S)
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    w265480 p m Φ ω γ (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using hs j hj
  · exact zero_mem _

theorem w265480.w317477 (hΦ : w362898 Φ) {γ : ℤ} (a : κ)
    (h : ∀ j (hj : j < m + 1), (p : ℤ) ^ j * (γ - 2 * j) ≤ ω ⟨(a, j), hj⟩) :
    w265480 p m Φ ω γ (w317477 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := by omega
  have hc : (w357961.w560388.w846893.w317477 p (fun _ : κ => m + 1) S a).coeff j =
      MvPolynomial.X (⟨(a, j), hj'⟩ : v973332 fun _ : κ => m + 1) := by
    simp [w357961.w560388.w846893.w317477, hj]
    rfl
  rw [hc]
  by_cases h' : Finsupp.single (⟨(a, j), hj'⟩ : v973332 fun _ : κ => m + 1) 1 = I
  swap
  · have : (MvPolynomial.X (⟨(a, j), hj'⟩ : v973332 fun _ : κ => m + 1) : v129527 S fun _ : κ => m + 1).coeff
        I = 0 := by
      erw [MvPolynomial.coeff_X', if_neg h']
    erw [this]
    exact zero_mem _
  · subst h'
    erw [MvPolynomial.coeff_X]
    try erw [if_pos rfl]
    refine hΦ.mono ?_ hΦ.one
    have := h j hj'
    have hw : Finsupp.weight ω (Finsupp.single (⟨(a, j), hj'⟩ : v973332 fun _ : κ => m + 1) 1) =
        ω ⟨(a, j), hj'⟩ := by
      first
        | (rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp)
        | (erw [Finsupp.weight_single]; simp)
    erw [hw]
    linarith

theorem w265480.v466343 [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {ι : Type}
    (γ : ι → ℤ) (z : w300491 p ι (v129527 S fun _ : κ => m + 1)) (h : ∀ l, w265480 p m Φ ω (γ l) (z l))
    (I' : v174850 fun _ : ι => m + 1) (I : v174850 fun _ : κ => m + 1) :
    (ev S _ z (monomial I' 1)).coeff I ∈
      Φ (Finsupp.weight ω I - Finsupp.weight
          (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I') := by
  have key := (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.2 ι γ z h I' I
  have e : ev S (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) =
      ev K (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [e]
  exact key

theorem w265480.eval [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (v129527 S fun _ : κ => m + 1))
    (z : ι → WittVector p (v129527 S fun _ : κ => m + 1)) (hf : ∀ b, w265480 p m Φ ω 0 (f b))
    (hz : ∀ l, w265480 p m Φ ω 0 (z l)) (F : MvPolynomial ι B) : w265480 p m Φ ω 0 (eval₂ f z F) := by
  induction F using MvPolynomial.induction_on with
  | C b => rw [eval₂_C]; exact hf b
  | add P Q hP hQ => rw [eval₂_add]; exact (w265480.add hSub hΦ hP hQ).1
  | mul_X P n hP =>
    rw [eval₂_mul, eval₂_X]
    have := w265480.mul hSub hΦ hP (hz n)
    rwa [add_zero] at this

theorem w265480.w373429 [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (v129527 S fun _ : κ => m + 1))
    (z : ι → WittVector p (v129527 S fun _ : κ => m + 1)) (hf : ∀ b, w265480 p m Φ ω 0 (f b))
    (hz : ∀ l, w265480 p m Φ ω (-1) (z l)) (F : MvPolynomial ι B) {d : ℕ} (hF : F.totalDegree ≤ d) :
    w265480 p m Φ ω (-d) (eval₂ f z F) := by
  classical
  rw [F.as_sum, eval₂_sum]
  refine w265480.v078602 hSub hΦ _ _ fun s hs => ?_
  rw [eval₂_monomial]
  have w728137 : w265480 p m Φ ω (∑ i ∈ s.support, ((s i : ℕ) : ℤ) * (-1))
      (∏ i ∈ s.support, z i ^ s i) :=
    w265480.v227210 hSub hΦ s.support _ (fun i => z i ^ s i) fun i _ => w265480.pow hSub hΦ (hz i) (s i)
  have hmul := w265480.mul hSub hΦ (hf (F.coeff s)) w728137
  refine w265480.mono hΦ ?_ hmul
  have w795580 : (s.sum fun _ e => e) ≤ F.totalDegree := le_totalDegree hs
  have hsum : (∑ i ∈ s.support, ((s i : ℕ) : ℤ)) = ((s.sum fun _ e => e : ℕ) : ℤ) := by
    simp [Finsupp.sum]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib, zero_add, hsum]
  omega

theorem w265480.v393700 [CharP K p] (hSub : v697191) (hΦ : w362898 Φ) {ι B : Type}
    [Fintype ι] [CommRing B] (f : B →+* WittVector p (v129527 S fun _ : κ => m + 1))
    (x y : ι → WittVector p (v129527 S fun _ : κ => m + 1)) (hf : ∀ b, w265480 p m Φ ω 0 (f b))
    (hx : ∀ l, w265480 p m Φ ω 0 (x l)) {γ : ℤ} (hγ : 0 ≤ γ) (hy : ∀ l, w265480 p m Φ ω γ (y l))
    (F : MvPolynomial ι B) :
    w265480 p m Φ ω γ (eval₂ f (fun l => x l + y l) F - eval₂ f x F) ∧
      w265480 p m Φ ω (2 * γ) (eval₂ f (fun l => x l + y l) F - eval₂ f x F -
        ∑ l, eval₂ f x (pderiv l F) * y l) := by
  classical
  have hxy : ∀ l, w265480 p m Φ ω 0 (x l + y l) :=
    fun l => (w265480.add hSub hΦ (hx l) (w265480.mono hΦ hγ (hy l))).1
  induction F using MvPolynomial.induction_on with
  | C b =>
    simp only [eval₂_C, sub_self, pderiv_C, eval₂_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨w265480.v665726 γ, w265480.v665726 _⟩
  | add P Q hP hQ =>
    have e1 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q) := by
      simp only [eval₂_add]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) -
        ∑ l, eval₂ f x (pderiv l (P + Q)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * y l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e2, e1]
    exact ⟨(w265480.add hSub hΦ hP.1 hQ.1).1, (w265480.add hSub hΦ hP.2 hQ.2).1⟩
  | mul_X P n hP =>
    have hs : ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        eval₂ f x P * y n + x n * ∑ l, eval₂ f x (pderiv l P) * y l := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro l _ hl
          simp [Pi.single_apply, Ne.symm hl]
        · simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        ring
    have e1 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * (x n + y n) + eval₂ f x P * y n := by
      simp only [eval₂_mul, eval₂_X]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) * x n +
          (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * y n := by
      rw [hs]; simp only [eval₂_mul, eval₂_X]; ring
    rw [e2, e1]
    have hPx := w265480.eval hSub hΦ f x hf hx P
    have a1 := w265480.mul hSub hΦ hP.1 (hxy n)
    have a2 := w265480.mul hSub hΦ hPx (hy n)
    rw [add_zero] at a1
    rw [zero_add] at a2
    have w747348 := w265480.mul hSub hΦ hP.2 (hx n)
    have w583709 := w265480.mul hSub hΦ hP.1 (hy n)
    rw [add_zero] at w747348
    rw [← two_mul] at w583709
    exact ⟨(w265480.add hSub hΦ a1 a2).1, (w265480.add hSub hΦ w747348 w583709).1⟩
end w265480

section w567799
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def w739323 (p m : ℕ) (Ψ : ℤ → ℕ → Submodule K S) (n : ℤ) :
    Submodule K (v129527 S fun _ : μ => m + 1) where
  carrier := {f | ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight
      (fun v : v973332 fun _ : μ => m + 1 => p ^ v.1.2) d)}
  add_mem' := by
    intro a b ha hb d
    rw [MvPolynomial.coeff_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := by
    intro d
    simp
  smul_mem' := by
    intro c a ha d
    rw [MvPolynomial.coeff_smul]
    exact Submodule.smul_mem _ c (ha d)

theorem w469935 {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S}
    (hmono : ∀ U a b, a ≤ b → Ψ a U ≤ Ψ b U) (h1 : (1 : S) ∈ Ψ 0 0)
    (hmul : ∀ a b U U', Ψ a U * Ψ b U' ≤ Ψ (a + b) (U + U')) :
    w362898 (w739323 (μ := μ) p m Ψ) := by
  classical
  refine ⟨fun a b hab f hf d => hmono _ a b hab (hf d), fun d => ?_, fun a b => ?_⟩
  · rw [MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simpa using h1
    · exact zero_mem _
  · rw [Submodule.mul_le]
    intro f hf g hg d
    rw [MvPolynomial.coeff_mul]
    refine Submodule.sum_mem _ fun w606797 huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have := hmul a b _ _ (Submodule.mul_mem_mul (hf w606797.1) (hg w606797.2))
    rwa [← map_add, huv] at this
end w567799

end w439130.w078010.w549697
