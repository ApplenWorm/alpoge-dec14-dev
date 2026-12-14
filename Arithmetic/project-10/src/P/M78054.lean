module
public import P.M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.v542217

namespace w047437
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

def w516845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : w007973 K n ι :=
  (w317477 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def w541857 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem w851645 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    w541857 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem v824598 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : w007973 K n ι} (h : A ∈ w271546 p _ K ω x) (hxy : x ≤ y) :
    A ∈ w271546 p _ K ω y := w606670.2 fun a ha => (w606670.1 h a ha).trans hxy

def v906890 {ι : Type} (hn : 0 < n) (l : ι) : v973332 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem w445827 {ι : Type} (hn : 0 < n) (l : ι) :
    (w317477 p (fun _ : ι => n) K l).coeff 0 = (X (v906890 hn l) : w007973 K n ι) := dif_pos hn

theorem w654678 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : w300491 p ι S) (l : ι) :
    ev K _ x ((w317477 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [w445827 hn, w695311]
  rfl

theorem w117167 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : w300491 p ι S) (l : ι) :
    ev K _ x (w516845 p K n l) = w541857 p n S (x l) := by
  rw [w516845, map_pow, w654678 hn, w851645]

theorem w465393 {ι : Type} (hn : 0 < n) (l : ι) : w516845 p K n l ∈ w271546 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w516845, w445827 hn, X_pow_eq_monomial]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [w269440, v906890, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

theorem v459462 {ι α : Type} (s : Finset α) (A : α → w007973 K n ι) (d : α → ℝ) (h : ∀ a ∈ s, A a ∈ w271546 p _ K 1 (d a)) :
    ∏ a ∈ s, A a ∈ w271546 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w101642 {ι : Type} (hn : 0 < n) {F : MvPolynomial ι ℤ} {c : ℕ} (hF : F.totalDegree ≤ c) :
    aeval (w516845 p K n) F ∈ w271546 p (fun _ : ι => n) K 1 c := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine zsmul_mem (v824598 (v459462 _ _ (fun l => (a l : ℝ) * 1) fun l _ => w539713 (w465393 hn l) _) ?_) _
  have := (le_totalDegree ha).trans hF
  simp only [mul_one]
  exact_mod_cast this

theorem w104209 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A) (F : MvPolynomial ι ℤ) :
    f (aeval x F) = aeval (fun l => f (x l)) F := by
  have : f.comp (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom = (aeval fun l => f (x l) : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp
  exact DFunLike.congr_fun this F

theorem w714155 {ι S : Type} [CommRing S] [Algebra (w080701.w702044 p) S] (x : ι → WittVector p S) (F : MvPolynomial ι ℤ) :
    w092630 p (w080701.w702044 p) x (up p F) = aeval x F := by
  have : (w092630 p (w080701.w702044 p) x).comp (MvPolynomial.map (Int.castRingHom _)) =
      (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [w092630]
  exact DFunLike.congr_fun this F

theorem w834034 {α β S : Type} [CommRing S] [Algebra (w080701.w702044 p) S] [CharP S p] (hn : 0 < n) (x : w300491 p (α ⊕ β) S)
    (F : MvPolynomial α ℤ) :
    ev (w080701.w702044 p) _ x (w445050 p (w080701.w702044 p) n (β := β) (up p F)) = w541857 p n S (aeval (x ∘ .inl) F) := by
  rw [w445050, w714155, map_pow, w851645]
  congr 1
  have h₁ := w104209 ((ev (w080701.w702044 p) (fun _ : α ⊕ β => n) x).toRingHom.comp WittVector.constantCoeff)
    (fun a => w317477 p (fun _ : α ⊕ β => n) (w080701.w702044 p) (.inl a)) F
  have h₂ := w104209 (WittVector.constantCoeff (p := p) (R := S)) (x ∘ .inl) F
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 2
  funext a
  exact w654678 hn x _

theorem w575918 {ι : Type} {A : w007973 K n ι} {c : ℝ} (t₀ : ℝ) (h : A ∈ w548977 p _ K 1 c) :
    A ∈ w271546 p _ K (fun _ => t₀) (t₀ * c) := by
  refine w606670.2 fun a ha => le_of_eq ?_
  rw [← w423200.1 h a ha]
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

variable {σ ν ζ φ : Type}

def w618177 (σ ν : Type) (f : Option φ) : Option ζ → v810589 σ ν φ ⊕ w153461 ζ φ :=
  fun o => o.elim (.inl (.inr (.inl f))) fun w => .inr (.inl (f, w))

theorem w698729 (f : Option φ) : Function.Injective (w618177 σ ν (ζ := ζ) f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [w618177]

def w007848 [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) : MvPolynomial (v810589 σ ν φ) ℤ :=
  rename .inl (hom k D) * (o097893 bi σ none *
    (X (.inl none) * (∏ f : φ, X (.inr (.inl (some f)))) * ∏ f : φ, X (.inr (.inr (f, 0)))))

theorem w073639 [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) :
    w931249 k D bi = w007848 k D bi * X (.inr (.inl none)) := by
  rw [w931249, w007848, v454453, Fintype.prod_option]
  ring

theorem w777304 [Fintype φ] {k : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (h : (hom k D).totalDegree ≤ k) :
    (w007848 k D bi).totalDegree ≤ k + 2 + 2 * Fintype.card φ := by
  have prod : ∀ g : φ → v810589 σ ν φ, (∏ f : φ, (X (g f) : MvPolynomial (v810589 σ ν φ) ℤ)).totalDegree ≤ Fintype.card φ :=
    fun g => (totalDegree_finset_prod _ _).trans (by simp)
  have h₀ := (totalDegree_rename_le (Sum.inl : _ → v810589 σ ν φ) (hom k D)).trans h
  have h₁ := prod fun f => .inr (.inl (some f))
  have h₂ := prod fun f => .inr (.inr (f, 0))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h₀ ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X _).le h₁)) h₂))))).trans (by omega)

theorem v779970 [Fintype φ] [DecidableEq φ] (hH : w409182) {k a : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} {bi : Option φ → ν} (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) {S : Type} [Field S] [CharP S p] (x : w300491 p (v810589 σ ν φ ⊕ w153461 ζ φ) S)
    (h0 : (aeval (x ∘ .inl) (w931249 k D bi)).coeff 0 ≠ 0)
    (hr : ∀ l, aeval (x ∘ .inl) (w931249 k D bi) * x (.inr l) = aeval (x ∘ .inl) (w800194 k a D b bi l)) :
    ∃ (t : w300491 p (σ ⊕ ν) S) (y : Option φ → w300491 p ζ S), (x (.inl (.inl none))).coeff 0 ≠ 0 ∧
      (x (.inl (.inl (some (.inr (bi none)))))).coeff 0 ≠ 0 ∧ (∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0) ∧
      (aeval t D).coeff 0 ≠ 0 ∧ (∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l) ∧
      (∀ f w, x (.inr (.inl (f, w))) = x (.inl (.inr (.inl f))) * y f w ∧ aeval t D * y f w = aeval t (b f w)) ∧
      ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
          x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) * x (.inl (.inr (.inl none))) ^ a ∧
        x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) =
          1 - x (.inl (.inr (.inr (f, 2)))) * x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ a := by
  have ne : ∀ {y : WittVector p S}, y.coeff 0 ≠ 0 → y ≠ 0 := fun h e => h (by rw [e, WittVector.zero_coeff])
  have left : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → y.coeff 0 ≠ 0 := fun h =>
    left_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have right : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → z.coeff 0 ≠ 0 := fun h =>
    right_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have split : ∀ f, aeval (x ∘ .inl) (v454453 σ ν (Finset.univ : Finset φ)) =
      aeval (x ∘ .inl) (v454453 σ ν (Finset.univ.erase f)) * x (.inl (.inr (.inr (f, 0)))) := fun f => by
    rw [v454453, v454453, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    simp only [map_mul, aeval_X, Function.comp]
    ring
  simp only [w931249, map_mul, aeval_rename, o097893, aeval_X] at h0 hr
  have hm := right (right h0)
  have hm' := hm
  rw [v454453, map_mul, map_mul, aeval_X] at hm'
  have hN := left (left hm')
  have hβ := left (right h0)
  have hn : ∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0 := fun f => by
    have := right (left hm')
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), map_mul, aeval_X] at this
    exact left this
  obtain ⟨N', hN'⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hN).exists_right_inv
  choose n' hn' using fun f => (WittVector.isUnit_of_coeff_zero_ne_zero _ (hn f)).exists_right_inv
  simp only [Function.comp] at hN' hN hβ
  have ht : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * (N' * x (.inl (.inl (some l)))) := fun l => by
    rw [← mul_assoc, hN', one_mul]
  have hom' : ∀ F : MvPolynomial (σ ⊕ ν) ℤ, F.totalDegree ≤ k → aeval ((x ∘ .inl) ∘ .inl) (hom k F) =
      x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) F :=
    fun F hF => ((hH _ k).1 F hF).2.2 _ _ _ ht
  have w706330 := left h0
  refine ⟨fun l => N' * x (.inl (.inl (some l))), fun f w => n' f * x (.inr (.inl (f, w))), hN, hβ, hn,
    right (hom' D hD ▸ w706330), ht, fun f w => ⟨by rw [← mul_assoc, hn', one_mul], ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · have h := hr (.inl (f, w))
    simp only [w800194, map_mul, aeval_rename, o097893, aeval_X, hom' D hD, hom' _ (hb f w), Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (ne hN)) (mul_ne_zero (ne hβ) (ne hm))) ?_
    simp only [Function.comp]
    linear_combination n' f * h + x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) (b f w) *
      x (.inl (.inl (some (.inr (bi none))))) * aeval (x ∘ .inl) (v454453 σ ν (Finset.univ : Finset φ)) * hn' f
  · have h := hr (.inr (f, 0))
    simp only [w800194, map_mul, map_pow, aeval_rename, o097893, aeval_X, if_true, split f, Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (ne w706330) (ne (left (split f ▸ hm)))) ?_
    linear_combination h
  · have h := hr (.inr (f, 1))
    simp only [w800194, map_mul, map_pow, map_sub, map_one, aeval_rename, o097893, aeval_X, one_ne_zero, if_false, split f,
      Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne w706330) (ne (left (split f ▸ hm)))) (ne hβ)) ?_
    linear_combination h

def bound (c n k : ℕ) : ℕ := n * k * (k + 3 + 2 * c) + 2

theorem w895743 (hT : v483322) (hH : w409182) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] {k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (Q₀ : w007973 (w080701.w702044 p) n σ) (R : Option φ → w007973 (w080701.w702044 p) n ζ) (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) (hQ : Q₀ ≠ 0) (w305288 : Q₀ ∈ w271546 p _ _ 1 k)
    (hR : ∀ f, R f ∈ w271546 p _ _ 1 k ∧ w049283 p n D (b f) (bi f) Q₀ (R f)) :
    ∃ P, v734020 p (w080701.w702044 p) n (up p (w931249 k D bi)) (fun l => up p (w800194 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) (bound (Fintype.card φ) n k) P ∧
      ∀ (τ : v810589 σ ν φ ⊕ w153461 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ w271546 p _ _ τ (t₀ * (n * k : ℕ)) := by
  obtain ⟨-, -, -, w345046, w773021⟩ := hT p (w080701.w702044 p) n
  choose R' w791281 _ hR' using fun f => w773021 k (R f) hn (hR f).1
  obtain ⟨Q', w387546, w970897, hQ'⟩ := w773021 k Q₀ hn w305288
  obtain ⟨a, ha⟩ : ∃ a, n * k = a + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hk).ne'
  have w963125 := fun f : Option φ => w345046 (w618177 σ ν (ζ := ζ) f) (w698729 f)
  have inj : Function.Injective fun s : Option σ => (.inl (.inl (s.map .inl)) : v810589 σ ν φ ⊕ w153461 ζ φ) := by
    rintro (_ | s) (_ | s') h <;> simp_all
  have w091949 : ∀ f, pull p _ n (w618177 σ ν f) (R' f) ∈ w271546 p _ (w080701.w702044 p) 1 (n * k : ℕ) := fun f =>
    (w963125 f).1 1 _ _ (w606670.2 fun c hc => (w423200.1 (w791281 f) c hc).le)
  have w641148 : n * k + 2 ≤ bound (Fintype.card φ) n k := by
    rw [bound]
    nlinarith [Nat.zero_le (n * k * (k + 2 + 2 * Fintype.card φ))]
  have val : ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] [CharP S p] (x : w300491 p (v810589 σ ν φ ⊕ w153461 ζ φ) S),
      (w092630 p (w080701.w702044 p) (x ∘ .inl) (up p (w931249 k D bi))).coeff 0 ≠ 0 →
      (∀ l, w092630 p (w080701.w702044 p) (x ∘ .inl) (up p (w931249 k D bi)) * x (.inr l) =
        w092630 p (w080701.w702044 p) (x ∘ .inl) (up p (w800194 k (n * k) D b bi l))) →
      ∃ (q : S) (r : Option φ → S), w541857 p n S (x (.inl (.inl (some (.inr (bi none)))))) ≠ 0 ∧
        ev _ _ x (pull p _ n (fun s : Option σ => .inl (.inl (s.map .inl))) Q') =
          w541857 p n S (x (.inl (.inl none))) ^ (n * k) * q ∧
        (∀ f, ev _ _ x (pull p _ n (w618177 σ ν f) (R' f)) = w541857 p n S (x (.inl (.inr (.inl f)))) ^ (n * k) * r f ∧
          w541857 p n S (x (.inl (.inl none))) * q = w541857 p n S (x (.inl (.inl (some (.inr (bi f)))))) * r f) ∧
        ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) *
              x (.inl (.inr (.inl none))) ^ (n * k) ∧
          x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) = 1 - x (.inl (.inr (.inr (f, 2)))) *
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ (n * k) := by
    intro S _ _ _ x h0 hr
    simp only [w714155] at h0 hr
    obtain ⟨t, y, hN, hβ, hn', w378312, ht, hy, w745081⟩ := v779970 hH hD hb x h0 hr
    refine ⟨ev _ _ (fun l => t (.inl l)) Q₀, fun f => ev _ _ (y f) (R f), pow_ne_zero _ hβ, ?_, fun f => ⟨?_, ?_⟩, w745081⟩
    · rw [(w345046 _ inj).2.2.1]
      exact hQ' S _ _ hN fun w => ht (.inl w)
    · rw [(w963125 f).2.2.1]
      exact hR' f S _ _ (hn' f) fun w => (hy f w).1
    · rw [(hR f).2 S t (y f) (Ne.isUnit w378312) fun w j _ => congrArg (·.coeff j) (hy f w).2, ht, map_mul, mul_assoc]
      rfl
  refine ⟨pull p _ n (w618177 σ ν none) (R' none), ⟨v824598 (w091949 none) (Nat.cast_le.2 (by omega)), fun f => ?_, ?_⟩,
    fun τ t₀ h₁ h₂ => (w963125 none).1 τ _ _ ?_⟩
  · refine ⟨w516845 p _ n (.inl (.inr (.inr (f, 2)))) * w516845 p _ n (.inr (.inr (f, 0))) *
      pull p _ n (w618177 σ ν (some f)) (R' (some f)) +
        w516845 p _ n (.inr (.inr (f, 1))) * pull p _ n (w618177 σ ν none) (R' none), ?_, ?_⟩
    · have w765248 : ((n * k : ℕ) : ℝ) + 2 ≤ bound (Fintype.card φ) n k := by exact_mod_cast w641148
      exact add_mem (v824598 (w294710 (w294710 (w465393 hn _) (w465393         hn _)) (w091949 _)) (by linarith))
        (v824598 (w294710 (w465393 hn _) (w091949 _)) (by linarith))
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
      obtain ⟨q, r, hβ, -, hr', w745081⟩ := val S x h0 hr
      have hA := congrArg (w541857 p n S) (w745081 f).1
      have hμ := congrArg (w541857 p n S) (w745081 f).2
      simp only [map_mul, map_pow, map_sub, map_one] at hA hμ
      have hu : ev _ _ x (w397321 p (w080701.w702044 p) n (β := w153461 ζ φ) (.inr (.inr (f, 0)) : v810589 σ ν φ)) = _ :=
        w117167 hn x (.inl (.inr (.inr (f, 0))))
      simp only [map_mul, map_sub, map_add, w117167 hn, hu, (hr' none).1, (hr' (some f)).1]
      refine mul_left_cancel₀ hβ ?_
      linear_combination (-(w541857 p n S (x (.inl (.inr (.inr (f, 2))))) *
          w541857 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) * r (some f))) * hA -
        (w541857 p n S (x (.inl (.inl (some (.inr (bi none)))))) * w541857 p n S (x (.inl (.inr (.inl none)))) ^ (n * k) *
          r none) * hμ +
        (w541857 p n S (x (.inl (.inr (.inr (f, 2))))) * w541857 p n S (x (.inl (.inr (.inr (f, 1))))) *
          w541857 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) *
          w541857 p n S (x (.inl (.inr (.inl none)))) ^ (n * k)) * ((hr' (some f)).2 - (hr' none).2)
  · refine ⟨Q', (n * k : ℕ), aeval (w516845 p _ n) (w007848 k D bi) ^ (n * k) * w516845 p _ n (.inl none) ^ a *
      w516845 p _ n (.inl (some (.inr (bi none)))), n * k, by omega, w970897 hQ, w387546, Nat.cast_le.2 (by omega), ?_, ?_⟩
    · refine v824598 (w294710 (w294710 (w539713 (w101642 hn (w777304 bi ((hH _ k).1 D hD).1)) _)
        (w539713 (w465393 hn _) _)) (w465393 hn _)) ?_
      have : n * k * (k + 2 + 2 * Fintype.card φ) + a * 1 + 1 ≤ bound (Fintype.card φ) n k := by
        rw [bound]
        nlinarith
      exact_mod_cast this
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
      obtain ⟨q, r, -, hq, hr', -⟩ := val S x h0 hr
      have hc : ev (w080701.w702044 p) _ (x ∘ .inl) (aeval (w516845 p (w080701.w702044 p) n) (w007848 k D bi)) =
          w541857 p n S (aeval (x ∘ .inl) (w007848 k D bi)) := by
        rw [w104209 (w541857 p n S)]
        refine (w104209 (ev (w080701.w702044 p) _ (x ∘ .inl)).toRingHom _ _).trans ?_
        congr 2
        funext l
        exact w117167 hn _ l
      rw [map_sub, map_mul, map_mul, map_pow, w834034 hn, hq, (hr' none).1, (w345046 _ Sum.inl_injective).2.2.1, map_mul,
        map_mul, map_pow, map_pow, hc, w117167 hn, w117167 hn, w073639, map_mul, map_mul, aeval_X, mul_pow, ha]
      simp only [Function.comp]
      linear_combination (w541857 p n S (aeval (x ∘ .inl) (w007848 k D bi)) ^ (a + 1) *
        w541857 p n S (x (.inl (.inr (.inl none)))) ^ (a + 1) * w541857 p n S (x (.inl (.inl none))) ^ a) * (hr' none).2
  · have : τ ∘ w618177 σ ν none = fun _ => t₀ := by
      funext o
      cases o with
      | none => exact h₁
      | some w => exact h₂ w
    rw [this]
    exact w575918 t₀ (w791281 none)

end w047437

theorem w441334 : w099640 := fun hT hH _ _ _ φ _ _ _ _ _ n k hn hk =>
  ⟨w047437.bound (Fintype.card φ) n k, fun _ _ D b bi Q₀ R => w047437.w895743 hT hH hn hk D b bi Q₀ R⟩

end w439130.w966260.w249689
