module
public import P.M04412
public import P.M65150
public import P.M35996
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w439130.V w439130.V.v748001 w439130.V.v748001.w547424 MvPolynomial
open w439130.w966260.w930355 (w526300 w748342 w473754 w192587 w856059 w289370
  w802252 w423254)
open Fintype (card)

namespace w001826

variable {κ : Type}

theorem w814784 {g g' : ℕ} {P : MvPolynomial κ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w248387 {a b : ℕ} {P Q : MvPolynomial κ ℤ} (hP : v992012 a P) (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w266155 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : v992012 a P) (k : ℕ) : v992012 (k * a) (P ^ k) :=
  ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (w473754 P k).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hP.2 k)⟩

theorem w524220 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) (h : ι → ℕ)
    (hf : ∀ i ∈ s, v992012 (h i) (f i)) : v992012 (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w248387 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem w418337 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) {k : ℕ} (hf : ∀ i ∈ s, v992012 k (f i)) :
    v992012 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (w856059 s f).trans ?_⟩
  calc ∑ i ∈ s, w526300 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ k * 2 ^ s.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := (pow_add _ _ _).symm

theorem w191211 {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : v992012 a (C m : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le _), by show w526300 (C m : MvPolynomial κ ℤ) ≤ _; rw [C_apply, w289370]; exact h⟩

theorem w231464 {a : ℕ} : v992012 a (0 : MvPolynomial κ ℤ) := by
  simpa using w191211 (κ := κ) (a := a) (m := 0) (by simp)

theorem w002415 {a : ℕ} : v992012 a (1 : MvPolynomial κ ℤ) := by
  simpa using w191211 (κ := κ) (a := a) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem w721313 (i : κ) : v992012 1 (X i : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_X i).le, by show w526300 (X i : MvPolynomial κ ℤ) ≤ _; rw [X, w289370]; norm_num⟩

theorem w480969 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : v992012 a P) : v992012 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, by show w526300 (-P) ≤ _; rw [w423254]; exact hP.2⟩

theorem w903527 {τ : Type} (f : κ → τ) {a : ℕ} {P : MvPolynomial κ ℤ} (hP : v992012 a P) :
    v992012 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show w526300 (rename f P) ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, w289370]


theorem w186369 {b : ℕ} {a : Polynomial (MvPolynomial κ ℤ)} (ha : w596923 b a) (j : ℕ) :
    w596923 (b + b) (Polynomial.hasseDeriv j a) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le a j).trans (by have := ha.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ b
  · have hc : (((k + j).choose j : ℕ) : MvPolynomial κ ℤ) = C (((k + j).choose j : ℕ) : ℤ) := by simp
    rw [hc]
    refine w248387 (w191211 ?_) (ha.2 _)
    rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := ha.1; omega), mul_zero]
    exact w231464

theorem w599319 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : v992012 a P) : w596923 a (Polynomial.C P) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_C]; split_ifs; exacts [hP, w231464]⟩

theorem w463627 {a : ℕ} (ha : 1 ≤ a) : w596923 a (Polynomial.X : Polynomial (MvPolynomial κ ℤ)) :=
  ⟨Polynomial.natDegree_X_le.trans ha, fun k => by
    rw [Polynomial.coeff_X]; split_ifs; exacts [w002415, w231464]⟩

theorem w204526 {a a' : ℕ} (h : a ≤ a') {p : Polynomial (MvPolynomial κ ℤ)} (hp : w596923 a p) :
    w596923 a' p :=
  ⟨hp.1.trans h, fun k => w814784 h (hp.2 k)⟩

theorem w628373 {a a' : ℕ} {α ι ω ψ : Type} {𝒞 : v748001 α ι ω ψ} (h : a ≤ a') (hC : w420545 a 𝒞) :
    w420545 a' 𝒞 :=
  ⟨w814784 h hC.1, w204526 h hC.2.1, fun f i => w204526 h (hC.2.2.1 f i),
    fun f => w204526 h (hC.2.2.2 f)⟩

variable {γ σ ν : Type}

theorem w064352 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b d : ℕ} (hd : a.natDegree ≤ d)
    (ha : ∀ k, v992012 b (a.coeff k)) : v992012 (b + d + (d + 1)) (w309995 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) := by
  rw [w309995, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  have h := w418337 (Finset.range (d + 1))
    (fun k => v926054 γ σ ν (a.coeff k) * (X (.inr (.inr none)) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ k)
    (k := b + d) fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine w814784 ?_ (w248387 (w903527 _ (ha k)) (w266155 (w721313 _) k))
      omega
  simpa using h

theorem w014355 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : w596923 b a) :
    v992012 (4 * b + 1) (w309995 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  w814784 (by omega) (w064352 ha.1 fun k => w814784 (Nat.le_add_right b b) (ha.2 k))

theorem w909892 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : w596923 b a)
    (j : ℕ) : v992012 (4 * b + 1) (w309995 (Polynomial.hasseDeriv j a) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  w814784 (by omega) (w064352 (d := b) ((Polynomial.natDegree_hasseDeriv_le a j).trans
    (by have := ha.1; omega)) (w186369 ha j).2)

theorem w386582 {ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) {b : ℕ} (hW : w596923 b 𝒜.W) :
    v992012 (4 * b + 1) (w231151 𝒜) := by
  have h := w909892 (γ := γ) (σ := σ) (ν := ν) hW 1
  rwa [Polynomial.hasseDeriv_one'] at h

theorem w153311 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : v992012 a P) : v992012 a (v926054 γ σ ν P) :=
  w903527 _ hP


theorem w783599 {ι : Type} [Fintype ι] (τ : MvPolynomial ι ℤ) (y : ι → MvPolynomial κ ℤ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)) =
      ∑ α ∈ τ.support, Polynomial.C (C (τ.coeff α) * ∏ j, y j ^ α j) * Polynomial.X ^ (∑ j, α j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.C_mul, map_prod]
  simp only [Polynomial.C_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : (algebraMap ℤ (Polynomial (MvPolynomial κ ℤ))) (τ.coeff α) = Polynomial.C (C (τ.coeff α)) := by simp
  rw [h]
  ring

theorem w890767 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {b : ℕ} (hτ : v992012 b τ)
    {α : ι →₀ ℕ} (hα : α ∈ τ.support) : ∑ j, α j ≤ b := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hτ.1

theorem w184356 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} (y : ι → MvPolynomial κ ℤ) {b : ℕ}
    (hτ : v992012 b τ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)).natDegree ≤ b := by
  rw [w783599]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (w890767 hτ hα)

theorem w373932 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {y : ι → MvPolynomial κ ℤ} {b Y : ℕ}
    (hτ : v992012 b τ) (hy : ∀ j, v992012 Y (y j)) (k : ℕ) :
    v992012 (b + b * Y) ((MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ :
      Polynomial (MvPolynomial κ ℤ)).coeff k) := by
  have hq : ∀ α ∈ τ.support, v992012 (b * Y) (∏ j, y j ^ α j) := fun α hα => by
    refine w814784 ?_ (w524220 Finset.univ _ (fun j => α j * Y) fun j _ => w266155 (hy j) _)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (w890767 hτ hα)
  rw [w783599, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_), (w856059 _ _).trans ?_⟩
  · split_ifs
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hq α hα).1.trans (Nat.le_add_left _ _)
    · simp
  · calc ∑ α ∈ τ.support, w526300 (if k = ∑ j, α j then C (τ.coeff α) * ∏ j, y j ^ α j else 0)
        ≤ ∑ α ∈ τ.support, (τ.coeff α).natAbs * 2 ^ (b * Y) := Finset.sum_le_sum fun α hα => by
          split_ifs
          · refine (w748342 _ _).trans (Nat.mul_le_mul (le_of_eq ?_) (hq α hα).2)
            rw [C_apply, w289370]
          · simp [w802252]
      _ = w526300 τ * 2 ^ (b * Y) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ b * 2 ^ (b * Y) := Nat.mul_le_mul_right _ hτ.2
      _ = 2 ^ (b + b * Y) := (pow_add _ _ _).symm

variable {ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

theorem w629854 {b : ℕ} (hW : w596923 b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    v992012 ((𝒜.W.natDegree - j) * (4 * b + 1)) (w478263 𝒜 j) := by
  have h := w248387 (w248387 (w266155 (w480969 (w002415 (κ := γ ⊕ (σ ⊕ Option ν)) (a := 0)))
    (𝒜.W.natDegree - j)) (w909892 hW (𝒜.W.natDegree - j)))
    (w266155 (w014355 (ν := ν) hW) (𝒜.W.natDegree - j - 1))
  refine w814784 (le_of_eq ?_) h
  have hj := j.isLt
  calc _ = (1 + (𝒜.W.natDegree - j - 1)) * (4 * b + 1) := by ring
    _ = _ := by rw [show 1 + (𝒜.W.natDegree - j - 1) = 𝒜.W.natDegree - j by omega]

theorem w054472 {b : ℕ} (hW : w596923 b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    v992012 (𝒜.W.natDegree * (4 * b + 1)) (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) := by
  refine w814784 (le_of_eq ?_) (w248387 (w629854 𝒜 hW j) (w266155 (w386582 𝒜 hW) j))
  have hj := j.isLt
  rw [← add_mul, Nat.sub_add_cancel hj.le]

theorem w852965 {b Y A : ℕ} (hτ : v992012 b τ) (hy : ∀ j, v992012 Y (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)))
    (hw : v992012 A (w231151 𝒜)) :
    v992012 (b + b * Y + b * (𝒜.W.natDegree * A) + (b + 1)) (w350342 𝒜 τ) := by
  have hm : (w730358 𝒜 τ).natDegree ≤ b := w184356 _ hτ
  have h := w418337 (Finset.range ((w730358 𝒜 τ).natDegree + 1))
    (fun k => (w730358 𝒜 τ).coeff k * (w231151 𝒜 ^ 𝒜.W.natDegree) ^ ((w730358 𝒜 τ).natDegree - k))
    (k := b + b * Y + b * (𝒜.W.natDegree * A)) fun k _ => by
      refine w814784 ?_ (w248387 (w373932 hτ hy k) (w266155 (w266155 hw _) _))
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ k).trans hm)) _
  rw [Finset.card_range] at h
  exact w814784 (by omega) h

theorem w929695 {b : ℕ} (hβ : ∀ f, w596923 b (𝒜.β f)) (s : Finset φ) :
    v992012 (s.card * (4 * b + 1)) (∏ f ∈ s, w309995 (𝒜.β f)) := by
  have h := w524220 s (fun f => w309995 (𝒜.β f)) (fun _ => 4 * b + 1) fun f _ => w014355 (hβ f)
  simpa using h

theorem w014367 (g : ℕ) :
    g + (2 * g + 1) * (4 * g + 1) + g * (4 * g + 1) + (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) +
      (4 * g + 1) + g * (4 * g + 1) ≤ 32 * (g + 1) ^ 3 := by
  nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]

variable [Fintype φ]

theorem w332144 {g : ℕ} (hg : M + card φ ≤ g) (hS : w420545 g 𝒜) (hτ : v992012 g τ) :
    w420545 (32 * (g + 1) ^ 3) (v929462 𝒜 M τ) := by
  have hN : 𝒜.W.natDegree ≤ g := hS.2.1.1
  have hex : w986759 𝒜 M ≤ 2 * g + 1 := by unfold w986759; omega
  have hw := w386582 𝒜 hS.2.1
  have hD : v992012 g (v926054 γ σ ν 𝒜.D) := w153311 hS.1
  have hW : ∀ e ≤ w986759 𝒜 M, v992012 ((2 * g + 1) * (4 * g + 1)) (w231151 𝒜 ^ e) := fun e he =>
    w814784 (Nat.mul_le_mul_right _ (he.trans hex)) (w266155 hw e)
  have hB : ∀ s : Finset φ, v992012 (g * (4 * g + 1)) (∏ f ∈ s, w309995 (𝒜.β f)) := fun s => by
    refine w814784 (Nat.mul_le_mul_right _ ?_) (w929695 𝒜 hS.2.2.2 s)
    have := Finset.card_le_univ s
    omega
  have hT : v992012 (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) (w350342 𝒜 τ) := by
    refine w814784 ?_ (w852965 𝒜 τ hτ (w054472 𝒜 hS.2.1) hw)
    have h1 : 𝒜.W.natDegree * (4 * g + 1) ≤ g * (4 * g + 1) := Nat.mul_le_mul_right _ hN
    have h2 := Nat.mul_le_mul_left g h1
    omega
  have hU : v992012 (g * (g * (4 * g + 1))) ((w231151 𝒜 ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree) := by
    refine w814784 ?_ (w266155 (w266155 hw _) _)
    have hm : (w730358 𝒜 τ).natDegree ≤ g := w184356 _ hτ
    exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hN)
  have hV : ∀ j ≤ M, v992012 (g * (4 * g + 1)) ((-w309995 𝒜.W) ^ j) := fun j hj => by
    refine w814784 (Nat.mul_le_mul_right _ ?_) (w266155 (w480969 (w014355 hS.2.1)) j)
    omega
  have hC : ∀ j, v992012 (g * (4 * g + 1)) (w478263 𝒜 j) := fun j => by
    refine w814784 (Nat.mul_le_mul_right _ ?_) (w629854 𝒜 hS.2.1 j)
    omega
  refine w628373 (w014367 g) ⟨?_, w463627 (by omega), fun f w => w599319 ?_,
    fun f => w599319 ?_⟩
  · refine w814784 ?_ (w248387 (w248387 (w248387 hD (hW _ le_rfl)) (hB _)) hT)
    omega
  · rcases w with j | ⟨_ | i, j⟩ | u
    · refine w814784 ?_
        (w248387 (w248387 (w248387 (w248387 hD (hW _ (Nat.sub_le _ _))) (hB _)) hT) (hC j))
      omega
    · refine w814784 ?_ (w248387 (w248387 (w248387 (w248387 (w248387 hD
        (hW _ (Nat.sub_le _ _))) (hB _)) hT) (w909892 (hS.2.2.2 f) j))
        (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine w814784 ?_ (w248387 (w248387 (w248387 (w248387 (hW _ (Nat.sub_le _ _))
        (hB _)) hT) (w909892 (hS.2.2.1 f i) j)) (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine w814784 ?_ (w248387 (w248387 (w248387 hD (hW _ le_rfl)) (hB _)) hU)
      omega
  · refine w814784 ?_
      (w248387 (w248387 (w248387 (hW _ le_rfl) (hB _)) hT) (w014355 (hS.2.2.2 f)))
    omega


theorem w097644 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 32 * (g + 1) ^ 3 ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.v269580 g) (by norm_num)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have h32 : 32 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.w397981 g)) (by norm_num)
  have hp : (g + 1) ^ 3 ≤ G^[3] g := hG.v049081 h1 h3
  exact hL.le (hG.v904578 h32 hp) (by norm_num)

end w001826

theorem w901169 : w001826 := by
  intro G G' hL γ σ ν ζ φ _ _ 𝒜 M g τ hg hS hτ
  exact ⟨w547424.v929462 𝒜 M τ, w001826.w628373 (w001826.w097644 hL g)
    (w001826.w332144 𝒜 M τ (by omega) hS hτ), w547424.w159858 𝒜 M τ⟩

end w439130.V.w618655.v477383
