module
public import P.M15303
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w530595
namespace w669249
open Polynomial w439130.V.w618655 NumberField Height Real

abbrev w937576 (d n : ℕ) : Type := (Fin d × Fin (n + 1)) ⊕ (Fin 3 × Fin (n + 1)) ⊕ Fin 3

variable {d n : ℕ}

section Field
variable {k : Type} [Field k]

def w374670 (u : w937576 d n → k) : k[X][X] :=
  ∑ i : Fin d, monomial i (∑ j : Fin (n + 1), monomial j (u (.inl (i, j))))

def w171812 (u : w937576 d n → k) (c : Fin 3) : k[X] :=
  ∑ j : Fin (n + 1), monomial j (u (.inr (.inl (c, j))))

private theorem w729261 {R : Type} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (i : ℕ) :
    ∑ t : Fin m, (if (t : ℕ) = i then f t else 0) = if h : i < m then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h' : (t : ℕ) = i) => h (by have := t.isLt; omega)

theorem w312777 (u : w937576 d n → k) (c : Fin 3) (j : ℕ) :
    (w171812 u c).coeff j = if h : j < n + 1 then u (.inr (.inl (c, ⟨j, h⟩))) else 0 := by
  simp only [w171812, finsetSum_coeff, coeff_monomial]
  exact w729261 (fun t : Fin (n + 1) => u (.inr (.inl (c, t)))) j

theorem w489289 (u : w937576 d n → k) (i j : ℕ) : ((w374670 u).coeff i).coeff j =
    if h : i < d then (if h' : j < n + 1 then u (.inl (⟨i, h⟩, ⟨j, h'⟩)) else 0) else 0 := by
  have hi : (w374670 u).coeff i = if h : i < d then
      ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (⟨i, h⟩, j))) else 0 := by
    simp only [w374670, finsetSum_coeff, coeff_monomial]
    exact w729261 (fun t : Fin d => ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (t, j)))) i
  rw [hi]
  by_cases h : i < d
  · simp only [dite_eq_left h, finsetSum_coeff, coeff_monomial]
    exact w729261 (fun t : Fin (n + 1) => u (.inl (⟨i, h⟩, t))) j
  · simp [dite_eq_right h]

theorem w764444 (u : w937576 d n → k) (c : Fin 3) : (w171812 u c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [w312777, dite_eq_right (by omega)]

theorem w087888 (u : w937576 d n → k) (hd : 0 < d) : (w374670 u).natDegree < d := by
  have : (w374670 u).natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    ext j
    rw [w489289, dite_eq_right (by omega)]
    simp
  omega

theorem w501176 (u : w937576 d n → k) (i : ℕ) : ((w374670 u).coeff i).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [w489289]
    split_ifs <;> first | omega | rfl

theorem w519478 (u : w937576 d n → k) (c : Fin 3) (v : k) :
    (w171812 u c).eval v = ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * v ^ (j : ℕ) := by
  simp [w171812, eval_finsetSum]

theorem w688355 (u : w937576 d n → k) (x y : k) : (w374670 u).evalEval x y =
    ∑ i : Fin d, ∑ j : Fin (n + 1), u (.inl (i, j)) * (x ^ (j : ℕ) * y ^ (i : ℕ)) := by
  simp [w374670, Polynomial.evalEval, eval_finsetSum, mul_assoc]

end Field

section System

abbrev v595696 (x : w937576 d n) : MvPolynomial (w937576 d n) ℤ := MvPolynomial.X x

def w365810 (z : Fin 2 → ℤ) : MvPolynomial (w937576 d n) ℤ :=
  ∑ i : Fin d, ∑ j : Fin (n + 1), MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * v595696 (.inl (i, j))

def w714402 (c : Fin 3) (a b : MvPolynomial (w937576 d n) ℤ) (e : ℕ) : MvPolynomial (w937576 d n) ℤ :=
  ∑ j : Fin (n + 1), v595696 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)

def w039953 (t : ℤ) : MvPolynomial (w937576 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (t ^ (j : ℕ)) * v595696 (.inr (.inl (0, j)))

def v748800 (z : Fin 2 → ℤ) : MvPolynomial (w937576 d n) ℤ :=
  MvPolynomial.C (z 0) * (w365810 z - v595696 (.inr (.inr 0)) * w039953 (z 0)) *
    (w365810 z - v595696 (.inr (.inr 1)) * w039953 (z 0)) *
      w714402 2 (w365810 z) (w039953 (z 0)) n - w714402 1 (w365810 z) (w039953 (z 0)) (n + 2)

def v015178 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (w937576 d n) ℤ :=
  v595696 (.inl (i₀, j₀)) * v595696 (.inr (.inl (0, e))) -
    v595696 (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then v595696 (.inr (.inl (0, j₀))) else 0)

def w802408 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (w937576 d n) ℤ :=
  v595696 (.inr (.inr 2)) * (v595696 (.inr (.inr 0)) - v595696 (.inr (.inr 1))) *
    w714402 1 (v595696 (.inr (.inr 0))) 1 n * w714402 1 (v595696 (.inr (.inr 1))) 1 n *
      v595696 (.inr (.inl (0, e))) * v015178 i₀ i₁ j₀ e - 1

def w215121 (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    Set (MvPolynomial (w937576 d n) ℤ) :=
  insert (w802408 i₀ i₁ j₀ e) (v748800 '' {z | z ∈ T ∧ z 0 ∉ E})

end System

section Values
variable {k : Type} [Field k] (u : w937576 d n → k)

theorem w674858 (c : Fin 3) (a b : MvPolynomial (w937576 d n) ℤ) (e : ℕ) :
    MvPolynomial.aeval u (w714402 c a b e) =
      ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * MvPolynomial.aeval u a ^ (j : ℕ) * MvPolynomial.aeval u b ^ (e - j) := by
  simp [w714402]

theorem w935798 (c : Fin 3) {a b : k} (hb : b ≠ 0) {e : ℕ} (he : n ≤ e) :
    ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j) = b ^ e * (w171812 u c).eval (a / b) := by
  rw [w519478, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  rw [hm, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem w540865 (t : ℤ) : MvPolynomial.aeval u (w039953 t) = (w171812 u 0).eval (t : k) := by
  rw [w519478]
  simp [w039953, mul_comm]

theorem w278140 (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (w365810 z) = (w374670 u).evalEval (z 0 : k) (z 1 : k) := by
  rw [w688355]
  simp [w365810, mul_comm]

theorem w760866 (z : Fin 2 → ℤ) (hb : (w171812 u 0).eval (z 0 : k) ≠ 0) :
    MvPolynomial.aeval u (v748800 z) = (w171812 u 0).eval (z 0 : k) ^ (n + 2) *
      (z 0 * (v080867 (w374670 u) (w171812 u 0) z - u (.inr (.inr 0))) *
        (v080867 (w374670 u) (w171812 u 0) z - u (.inr (.inr 1))) *
          (w171812 u 2).eval (v080867 (w374670 u) (w171812 u 0) z) -
        (w171812 u 1).eval (v080867 (w374670 u) (w171812 u 0) z)) := by
  simp only [v748800, map_sub, map_mul, w674858, w540865, w278140,
    MvPolynomial.aeval_X, eq_intCast, map_intCast]
  rw [w935798 u 2 hb le_rfl, w935798 u 1 hb (by omega)]
  have w573381 : (w374670 u).evalEval (z 0 : k) (z 1 : k) =
      v080867 (w374670 u) (w171812 u 0) z * (w171812 u 0).eval (z 0 : k) := by
    rw [v080867, div_mul_cancel₀ _ hb]
  rw [show (w374670 u).evalEval (z 0 : k) (z 1 : k) / (w171812 u 0).eval (z 0 : k) =
    v080867 (w374670 u) (w171812 u 0) z from rfl, w573381]
  ring

theorem w389597 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial.aeval u (v015178 i₀ i₁ j₀ e) =
    u (.inl (i₀, j₀)) * u (.inr (.inl (0, e))) -
      u (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then u (.inr (.inl (0, j₀))) else 0) := by
  simp only [v015178, map_sub, map_mul, MvPolynomial.aeval_X]
  split_ifs <;> simp

theorem w479856 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    MvPolynomial.aeval u (w802408 i₀ i₁ j₀ e) = u (.inr (.inr 2)) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) *
      (w171812 u 1).eval (u (.inr (.inr 0))) * (w171812 u 1).eval (u (.inr (.inr 1))) *
        u (.inr (.inl (0, e))) * MvPolynomial.aeval u (v015178 i₀ i₁ j₀ e) - 1 := by
  simp only [w802408, map_sub, map_mul, map_one, w674858, MvPolynomial.aeval_X]
  rw [w935798 u 1 one_ne_zero le_rfl, w935798 u 1 one_ne_zero le_rfl]
  simp

end Values

section Data

theorem w716572 {F : Type} [Field F] [CharZero F] (S : F → Prop) (w209012 : S 0) {T : Finset (Fin 2 → ℤ)}
    {E : Finset ℤ} (hE : E.card ≤ n) {i₀ i₁ : Fin d} (hi₁ : (i₁ : ℕ) = 0) {j₀ e : Fin (n + 1)}
    (u : w937576 d n → F) (hS : ∀ x, S (u x)) (hu : v915932 (w215121 T E i₀ i₁ j₀ e) u) :
    w993515 S d (2 * n) T := by
  classical
  have hinv := hu _ (Set.mem_insert _ _)
  rw [w479856, sub_eq_zero] at hinv
  have w713276 := one_ne_zero (α := F)
  rw [← hinv] at w713276
  simp only [mul_ne_zero_iff] at w713276
  obtain ⟨⟨⟨⟨⟨-, hαβ⟩, hpα⟩, w298629⟩, hbe⟩, hm⟩ := w713276
  have hcoeff : ∀ c : Fin 3, ∀ j, S ((w171812 u c).coeff j) := fun c j => by
    rw [w312777]
    split_ifs
    exacts [hS _, w209012]
  have hB : w171812 u 0 ≠ 0 := fun h => hbe (by
    have := congrArg (fun q : F[X] => q.coeff e) h
    simp only [w312777, dite_eq_left e.isLt, coeff_zero] at this
    exact this)
  refine ⟨w374670 u, w171812 u 0, w171812 u 1, w171812 u 2, u (.inr (.inr 0)), u (.inr (.inr 1)),
    E ∪ ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (w171812 u 0).eval (t : F) = 0),
    ⟨w087888 u (Nat.zero_lt_of_lt i₀.isLt), fun i => (w501176 u i).trans
      (by omega), hB, (w764444 u 0).trans (by omega), fun i j => ?_, hcoeff 0⟩, ?_, sub_ne_zero.1 hαβ,
    hpα, w298629, (w764444 u 1).trans (by omega), (w764444 u 2).trans (by omega), hS _, hS _,
    fun j => ⟨hcoeff 1 j, hcoeff 2 j⟩, ?_, ?_⟩
  · rw [w489289]
    split_ifs
    exacts [hS _, w209012, w209012]
  · intro c hc
    have key : ∀ (i : Fin d) (j : Fin (n + 1)),
        u (.inl (i, j)) = if (i : ℕ) = 0 then c * u (.inr (.inl (0, j))) else 0 := by
      intro i j
      have h := congrArg (fun A : F[X][X] => (A.coeff i).coeff j) hc
      simp only [w489289, coeff_C] at h
      rw [dite_eq_left i.isLt, dite_eq_left j.isLt] at h
      rw [h]
      split_ifs <;> simp [w312777, not_lt.2 (Fin.is_le j)]
    refine hm ?_
    rw [w389597, key i₀ j₀, key i₁ e, hi₁]
    split_ifs <;> simp_all
    ring
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (w171812 u 0).eval (t : F) = 0).card ≤ n := by
      refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : F)) (t := (w171812 u 0).roots.toFinset) ?_
        (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (w764444 u 0)))
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      simp [Multiset.mem_toFinset, mem_roots hB, ht.2]
    omega
  · intro z hz w332046
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and] at w332046
    have hb : (w171812 u 0).eval (z 0 : F) ≠ 0 := w332046.2 ⟨z, hz, rfl⟩
    refine ⟨hb, ?_⟩
    have h := hu _ (Set.mem_insert_of_mem _ ⟨z, ⟨hz, w332046.1⟩, rfl⟩)
    rw [w760866 u z hb, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left (pow_ne_zero _ hb))

end Data

section Zero
variable {k : Type} [Field k]

theorem w952872 {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {A : k[X][X]} {B p r : k[X]} {α β : k}
    (hA : A.natDegree < d) (w908940 : ∀ i, (A.coeff i).natDegree ≤ n) (hB : B.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (hαβ : α ≠ β) (hpα : p.eval α ≠ 0) (w298629 : p.eval β ≠ 0)
    (hT : ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧
      z 0 * (v080867 A B z - α) * (v080867 A B z - β) * r.eval (v080867 A B z) = p.eval (v080867 A B z))
    {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hbe : B.coeff e ≠ 0)
    (hm : (A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0) ≠ 0) :
    ∃ u : w937576 d n → k, v915932 (w215121 T E i₀ i₁ j₀ e) u := by
  have w713276 : (α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hαβ) hpα) w298629) hbe) hm
  obtain ⟨w, hw⟩ : ∃ w : k, 1 = w * ((α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0))) :=
    ⟨_, (inv_mul_cancel₀ w713276).symm⟩
  set u : w937576 d n → k := Sum.elim (fun x => (A.coeff x.1).coeff x.2)
    (Sum.elim (fun x => (![B, p, r] x.1).coeff x.2) ![α, β, w])
  have w724196 : ∀ c : Fin 3, w171812 u c = ![B, p, r] c := by
    intro c
    ext j
    rw [w312777]
    split_ifs with h
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      fin_cases c <;> simp <;> omega
  have hnum : w374670 u = A := by
    ext i j
    rw [w489289]
    split_ifs with h h'
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt ((w908940 i).trans_lt (by omega))).symm
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)]
      simp
  have h0 : w171812 u 0 = B := w724196 0
  have h1 : w171812 u 1 = p := w724196 1
  have h2 : w171812 u 2 = r := w724196 2
  refine ⟨u, fun f hf => ?_⟩
  rcases hf with rfl | ⟨z, ⟨hz, w332046⟩, rfl⟩
  · rw [w479856, w389597, h1]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [sub_eq_zero, hw]
    split_ifs <;> simp <;> ring
  · obtain ⟨hb, hz'⟩ := hT z hz w332046
    rw [← h0] at hb
    rw [w760866 u z hb, hnum, h0, h1, h2]
    simp [u, hz']
end Zero

section w991617
variable {σ : Type}

def w077896 (e s : ℕ) (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ e ∧ v992012 s P

theorem w077896.mono {e e' s s' : ℕ} {P : MvPolynomial σ ℤ} (h : w077896 e s P) (he : e ≤ e') (hs : s ≤ s') :
    w077896 e' s' P :=
  ⟨h.1.trans he, (w951798 σ σ s s' P 0).1 hs h.2⟩

theorem w433414 (x : σ) : w077896 1 1 (MvPolynomial.X x : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_X x).le, (w951798 σ σ 0 0 0 0).2.2.1 x⟩

theorem w094677 (e s : ℕ) : w077896 e s (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, (w951798 σ σ s 0 0 0).2.1⟩

theorem w953902 {s : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ s) : w077896 0 s (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_C m).le, (w951798 σ σ s 0 0 0).2.2.2.1 m h⟩

theorem w759946 (e s : ℕ) : w077896 e s (1 : MvPolynomial σ ℤ) := by
  simpa using (w953902 (σ := σ) (s := s) (m := 1) (by simp [Nat.one_le_two_pow])).mono (Nat.zero_le e) le_rfl

theorem w077896.v121055 {e s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : w077896 e s P) (hQ : w077896 e s Q) : w077896 e (s + 1) (P - Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [sub_eq_add_neg]
  exact (w951798 σ σ s s P (-Q)).2.2.2.2.2.1 hP.2 ((w951798 σ σ s s Q 0).2.2.2.2.1 hQ.2)

theorem w077896.mul {e e' s s' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : w077896 e s P) (hQ : w077896 e' s' Q) :
    w077896 (e + e') (s + s') (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.1 hQ.1),
    (w951798 σ σ s s' P Q).2.2.2.2.2.2.1 hP.2 hQ.2⟩

theorem w077896.pow {e s : ℕ} {P : MvPolynomial σ ℤ} (hP : w077896 e s P) (m : ℕ) : w077896 (m * e) (m * s) (P ^ m) :=
  ⟨(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1),
    (w951798 σ σ s 0 P 0).2.2.2.2.2.2.2.1 hP.2 m⟩

theorem w202549 {ι : Type} {e s : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ t, w077896 e s (f i)) :
    w077896 e (s + t.card) (∑ i ∈ t, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := w951798 σ ι s 0 0 0
  exact ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1),
    (hsum t f fun i hi => (h i hi).2).1⟩

theorem w077896.v339805 {e s : ℕ} {P : MvPolynomial σ ℤ} (h : w077896 e s P) : v686540 e s P := by
  refine ⟨h.1, ?_⟩
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h.2.2
  have w354342 : (2 : ℝ) ^ s ≤ exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) s
  refine le_trans (le_of_eq ?_) (h2.trans w354342)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

end w991617

section w756325
variable {L : ℕ}

theorem w813583 (hdn : d ≤ n) {z : Fin 2 → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2 ^ L) :
    w077896 1 ((2 * n + 1) * L + 2 * n + 2) (w365810 (d := d) (n := n) z) := by
  have w220495 : ∀ (i : Fin d) (j : Fin (n + 1)), w077896 1 (2 * n * L + 1)
      (MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * v595696 (d := d) (n := n) (.inl (i, j))) := by
    intro i j
    refine ((w953902 ?_).mul (w433414 _)).mono (by omega) le_rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    have hi : (i : ℕ) ≤ n := (Nat.le_of_lt i.isLt).trans hdn
    calc (z 0).natAbs ^ (j : ℕ) * (z 1).natAbs ^ (i : ℕ) ≤ (2 ^ L) ^ (j : ℕ) * (2 ^ L) ^ (i : ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hz 0) _) (Nat.pow_le_pow_left (hz 1) _)
      _ = 2 ^ (L * j + L * i) := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (2 * n * L) := Nat.pow_le_pow_right (by norm_num) (by
          calc L * j + L * i ≤ L * n + L * n := add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hi)
            _ = 2 * n * L := by ring)
  have := w202549 Finset.univ _ fun i (_ : i ∈ Finset.univ) =>
    w202549 Finset.univ _ fun j (_ : j ∈ Finset.univ) => w220495 i j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem w479596 {t : ℤ} (ht : t.natAbs ≤ 2 ^ L) :
    w077896 1 ((2 * n + 1) * L + 2 * n + 2) (w039953 (d := d) (n := n) t) := by
  have w220495 : ∀ j : Fin (n + 1), w077896 1 (n * L + 1)
      (MvPolynomial.C (t ^ (j : ℕ)) * v595696 (d := d) (n := n) (.inr (.inl (0, j)))) := by
    intro j
    refine ((w953902 ?_).mul (w433414 _)).mono (by omega) le_rfl
    rw [Int.natAbs_pow]
    calc t.natAbs ^ (j : ℕ) ≤ (2 ^ L) ^ (j : ℕ) := Nat.pow_le_pow_left ht _
      _ = 2 ^ (L * j) := by rw [pow_mul]
      _ ≤ 2 ^ (n * L) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.isLt))
  have := w202549 Finset.univ _ fun j (_ : j ∈ Finset.univ) => w220495 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem w581338 {s e : ℕ} {a b : MvPolynomial (w937576 d n) ℤ} (ha : w077896 1 s a) (hb : w077896 1 s b)
    (hs : 1 ≤ s) (he : n ≤ e) (c : Fin 3) : w077896 (e + 1) ((e + 1) * s + (n + 1)) (w714402 c a b e) := by
  have w220495 : ∀ j : Fin (n + 1), w077896 (e + 1) ((e + 1) * s)
      (v595696 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)) := by
    intro j
    have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
    have h1 : 1 + (j : ℕ) * 1 + (e - j) * 1 = e + 1 := by omega
    have h2 : s + (j : ℕ) * s + (e - j) * s = (e + 1) * s := by
      rw [← h1]
      ring
    exact ((((w433414 _).mono le_rfl hs).mul (ha.pow j)).mul (hb.pow (e - j))).mono h1.le h2.le
  have := w202549 Finset.univ _ fun j (_ : j ∈ Finset.univ) => w220495 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem w001463 {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hdn : d ≤ n)
    (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ L) : ∀ f ∈ w215121 T E i₀ i₁ j₀ e,
      w077896 ((n + 3) ^ 2) ((2 * n + 8) * ((2 * n + 1) * L + 2 * n + 2) + 2 * n + 4) f := by
  set S := (2 * n + 1) * L + 2 * n + 2 with hS
  have hX : ∀ x : w937576 d n, w077896 1 S (v595696 x) := fun x => (w433414 x).mono le_rfl (by omega)
  have h1 : w077896 1 S (1 : MvPolynomial (w937576 d n) ℤ) := w759946 1 S
  rintro f (rfl | ⟨z, ⟨w650175, -⟩, rfl⟩)
  · have hαβ := (hX (.inr (.inr 0))).v121055 (hX (.inr (.inr 1)))
    have hpα := w581338 (hX (.inr (.inr 0))) h1 (by omega) le_rfl 1
    have w298629 := w581338 (hX (.inr (.inr 1))) h1 (by omega) le_rfl 1
    have w919490 : w077896 1 S (if (i₀ : ℕ) = 0 then v595696 (d := d) (n := n) (.inr (.inl (0, j₀))) else 0) := by
      split_ifs
      exacts [hX _, w094677 1 S]
    have w159613 := ((hX (.inl (i₀, j₀))).mul (hX (.inr (.inl (0, e))))).v121055 ((hX (.inl (i₁, e))).mul w919490)
    have w728137 := (((((hX (.inr (.inr 2))).mul hαβ).mul hpα).mul w298629).mul (hX (.inr (.inl (0, e))))).mul w159613
    exact (w728137.mono (by nlinarith) (by nlinarith)).v121055 (w759946 _ _)
  · have hA := w813583 (d := d) hdn (hz z w650175)
    have hB := w479596 (d := d) (n := n) (hz z w650175 0)
    have hC : w077896 1 S (MvPolynomial.C (z 0) : MvPolynomial (w937576 d n) ℤ) :=
      (w953902 ((hz z w650175 0).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))).mono (by omega) le_rfl
    have hD : ∀ x, w077896 2 (S + S + 1) (w365810 (d := d) (n := n) z - v595696 x * w039953 (z 0)) :=
      fun x => (hA.mono (by omega) (by omega)).v121055 ((hX x).mul hB)
    have h2 := w581338 hA hB (by omega) le_rfl 2
    have h3 := w581338 hA hB (by omega) (by omega : n ≤ n + 2) 1
    have w728137 := ((hC.mul (hD (.inr (.inr 0)))).mul (hD (.inr (.inr 1)))).mul h2
    exact (w728137.mono (by nlinarith) (by nlinarith)).v121055 (h3.mono (by nlinarith) (by nlinarith))

end w756325

section Bounds

theorem w997247 {J : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ exp J) : m.natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := by
  have h1 : exp J ≤ exp (⌈J⌉₊ : ℝ) := exp_le_exp.2 (Nat.le_ceil J)
  have h2 : exp (⌈J⌉₊ : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈J⌉₊) := by
    rw [← mul_one (⌈J⌉₊ : ℝ), Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by norm_num; linarith [Real.exp_one_lt_d9]) _
  have : ((m.natAbs : ℕ) : ℝ) ≤ ((2 ^ (2 * ⌈J⌉₊) : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast this

def w888671 (n : ℕ) : ℕ := (2 * n + 8) * (6 * n + 4) + 2 * n + 5

theorem w686685 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G ((n + 3) ^ 2) * (2 * w888671 n) ≤ G' n := by
  have g1 : n + 3 ≤ G^[3] n := hG.1.w877084 3 n
  have g2 : (n + 3) ^ 2 ≤ G^[4] n := by
    rw [sq]
    exact hG.1.v904578 g1 g1
  have w731638 : G ((n + 3) ^ 2) ≤ G^[5] n := hG.1.v073861 g2
  have w969539 : n + 12 ≤ G^[12] n := hG.1.w877084 12 n
  have w120277 : (n + 12) * (n + 12) ≤ G^[13] n := hG.1.v904578 w969539 w969539
  have w393090 : (n + 12) * (n + 12) * (n + 12) ≤ G^[14] n := hG.1.v904578 w120277 (hG.1.up w969539 (by norm_num))
  have w002667 : 2 * w888671 n ≤ G^[14] n := le_trans (by unfold w888671; nlinarith) w393090
  have w817409 : G ((n + 3) ^ 2) * (2 * w888671 n) ≤ G^[15] n := hG.1.v904578 (hG.1.up w731638 (by norm_num)) w002667
  exact hG.le w817409 (by norm_num)

theorem v022012 (n K : ℕ) (hK : 1 ≤ K) :
    1 + ((2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) + 2 * n + 4) ≤ w888671 n * K := by
  unfold w888671
  have h1 : (2 * n + 1) * (2 * K) + 2 * n + 2 ≤ (6 * n + 4) * K := by nlinarith
  have h2 : (2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) ≤ (2 * n + 8) * ((6 * n + 4) * K) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

end Bounds

end w669249

open Polynomial w439130.V.w618655 NumberField Height Real w669249 in
theorem w533915 : ∀ (G G' : ℕ → ℕ) (hG : Lift G G') (zero : w830581 G), w023300 G' w993515 := by
  intro G G' hG zero d n J T hdn w513829 hT hD
  obtain ⟨A, B, p, r, α, β, E, ⟨w057948, w908940, hB0, w109975, -, -⟩, w539986, hαβ, hpα, w298629, hp, hr, -, -, -, hE, w756927⟩ := hD
  have hd : 0 < d := by omega
  have hbe : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hB0
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.coeff i).coeff j ≠
      ((C (C ((A.coeff 0).coeff B.natDegree / B.coeff B.natDegree) * B)).coeff i).coeff j := by
    by_contra! h
    exact w539986 _ (Polynomial.ext fun i => Polynomial.ext fun j => h i j)
  have hi : i < d := by
    by_contra hi
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), coeff_C, ite_eq_right (by omega)]
  have hj : j < n + 1 := by
    by_contra hj
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := A.coeff i) (n := j) ((w908940 i).trans_lt (by omega)), coeff_C]
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (w109975.trans_lt (by omega)), mul_zero]
    · rfl
  have hm : (A.coeff i).coeff j * B.coeff B.natDegree -
      (A.coeff 0).coeff B.natDegree * (if i = 0 then B.coeff j else 0) ≠ 0 := by
    intro h0
    refine hij ?_
    rw [coeff_C]
    split_ifs at h0 ⊢ with w802658
    · rw [coeff_C_mul]
      field_simp
      linear_combination h0
    · rw [mul_zero, sub_zero, mul_eq_zero] at h0
      rw [coeff_zero]
      exact h0.resolve_right hbe
  obtain ⟨u, hu⟩ := w952872 (E := E) (i₀ := ⟨i, hi⟩) (i₁ := ⟨0, hd⟩) (j₀ := ⟨j, hj⟩)
    (e := ⟨B.natDegree, by omega⟩) w057948 w908940 w109975 hp hr hαβ hpα w298629 w756927 hbe hm
  have hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := fun z hz i => w997247 (hT z hz i)
  have hcard : Fintype.card (w937576 d n) ≤ (n + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨F, _, _, v, w740289, w573381, w774704⟩ := zero ((n + 3) ^ 2) _ (w937576 d n) _ hcard (Nat.cast_nonneg _)
    (fun f hf => (w001463 hdn hz f hf).v339805) ⟨u, hu⟩
  have hK : 1 ≤ ⌈J⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp; linarith)
  have w439717 : (⌈J⌉₊ : ℝ) ≤ 2 * J := by linarith [Nat.ceil_lt_add_one (show 0 ≤ J by linarith)]
  have hN := w686685 hG n
  have key : (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
      G' n * J := by
    have h1 : (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
        w888671 n * (2 * J) := by
      have := v022012 n ⌈J⌉₊ hK
      have h' : ((1 + ((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4) : ℕ) : ℝ) ≤
          ((w888671 n * ⌈J⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith [(Nat.cast_nonneg (w888671 n) : (0 : ℝ) ≤ _)]
    have hN' : (G ((n + 3) ^ 2) : ℝ) * (2 * w888671 n) ≤ G' n := by exact_mod_cast hN
    calc (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ))
        ≤ G ((n + 3) ^ 2) * (w888671 n * (2 * J)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = G ((n + 3) ^ 2) * (2 * w888671 n) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hN' (by linarith)
  have w875819 : G ((n + 3) ^ 2) ≤ G' n :=
    le_trans (Nat.le_mul_of_pos_right _ (by unfold w888671; omega)) hN
  refine ⟨F, _, _, ⟨w740289.1.trans w875819, w740289.2.trans key⟩,
    w716572 _ ?_ (by omega) rfl v (fun x => (w774704 x).trans key) w573381⟩
  simp only [logHeight₁_zero]
  positivity

end w387988.w530595
