import Q.M32042

noncomputable section

namespace w403962

open w548559

theorem w797579 {S : Type} [CommRing S] (Φ : w560912 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Φ.mul ih h

theorem w104459 {S ι : Type} [CommRing S] (Φ : w560912 S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Φ.F (w i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Φ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Φ.mul (h i (Finset.mem_cons_self i t)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

open MvPolynomial

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def w603586 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by simp
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem w168565 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ w603586 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x :=
  Iff.rfl

theorem w582920 (a : R) : C a ∈ w603586 (σ := σ) w 0 := by
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem w035019 (v : σ) : (X v : MvPolynomial σ R) ∈ w603586 w (w v) := by
  intro b hb
  rw [X] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def w075054 : w560912 (MvPolynomial σ R) where
  F := w603586 w
  one := C_1 (R := R) ▸ w582920 w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem w577907 : Monotone (w075054 (R := R) w).F :=
  fun _ _ hxy _ hP b hb => (hP b hb).trans hxy

theorem w200735 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ w603586 w (N : ℤ) ↔ w821299 w N P := by
  simp only [w168565, w821299, Nat.cast_le]

theorem w410214 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ w603586 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ w603586 w' (Finsupp.weight w b) := by
  have h : _ ∈ w603586 w' _ := w104459 (w075054 w') b.support (fun v => φ v ^ b v)
    (fun v => (b v * w v : ℕ)) fun v _ => by
      simpa using w797579 (w075054 w') (hφ v) (b v)
  simpa [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum] using h

theorem w338339 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ w603586 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ w603586 w x) :
    aeval φ Q ∈ w603586 w' x := by
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (w075054 w').mul (w582920 w' (Q.coeff b))
    (w410214 w w' φ hφ b)
  rw [zero_add] at h
  exact w577907 w' (hQ b hb) h

end w403962
