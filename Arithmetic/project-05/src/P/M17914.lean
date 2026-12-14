module

public import P.M71318

@[expose] public section

noncomputable section

namespace w439130.V.w052580.w033809

open MvPolynomial Encodable w439130.V.w618655

section w360321

lemma w074295 {K : Type} [CommRing K] {s : Set ℕ} (ξ ζ : ℕ → K)
    (h : ∀ t ∈ s, ξ t = ζ t) (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ s) :
    aeval ξ f = aeval ζ f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    simp [h t ht]
  | algebraMap z => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

def w249115 (a n s b : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → ℕ :=
  Sum.elim (fun i => (i : ℕ)) (Sum.elim (fun u => b + 2 * (u : ℕ)) fun v => b + 2 * (n + (v : ℕ)))

lemma w716127 (a n s b : ℕ) (hb : a ≤ b) :
    Function.Injective (w249115 a n s b) := by
  intro i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [w249115, Sum.elim_inl, Sum.elim_inr] at hij
  · exact congrArg Sum.inl (Fin.ext hij)
  · have := i.2; omega
  · have := i.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · have := i.2; omega
  · have := j.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

lemma w141888 {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (C : w624375 y n) (r c : Fin C.s) :
    aeval (Sum.elim y C.x) (∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ r) *
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c)) =
      if r = c then 1 else 0 := by
  set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
  set φ := (aeval (Sum.elim y C.x) : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ →ₐ[ℤ] K)
  have hunit : φ C.inv * (φ.mapMatrix M).det = 1 := by
    have := C.unit
    rw [map_mul, AlgHom.map_det] at this
    exact this
  have key : (φ.mapMatrix M) * (φ.mapMatrix M).adjugate = (φ.mapMatrix M).det • 1 :=
    Matrix.mul_adjugate _
  have h := congrFun (congrFun key r) c
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [map_sum]
  simp only [map_mul]
  have hadj : ∀ l, φ (M.adjugate l c) = (φ.mapMatrix M).adjugate l c := fun l => by
    have := congrFun (congrFun (RingHom.map_adjugate φ.toRingHom M) l) c
    simpa using this
  simp only [hadj]
  calc ∑ l, φ (pderiv (Sum.inr (Sum.inr l)) (C.ρ r)) * (φ C.inv * (φ.mapMatrix M).adjugate l c)
      = φ C.inv * ∑ l, (φ.mapMatrix M) r l * (φ.mapMatrix M).adjugate l c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
        ring
    _ = if r = c then 1 else 0 := by
        rw [h, ← mul_assoc, hunit, one_mul]

def w308984 (hL : w173926) (f : MvPolynomial ℕ ℤ) : v107705 := (v281767 hL f).choose

lemma w264803 (hL : w173926) (f : MvPolynomial ℕ ℤ) :
    w066001 (w308984 hL f) = f :=
  (v281767 hL f).choose_spec.1

def w897399 (hL : w173926) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K} (b : ℕ)
    (C : w624375 y n) (w881442 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) ×
      (Fin n ⊕ Fin C.s)) : w659906 :=
  (List.ofFn (fun u : Fin n => b + 2 * (u : ℕ)),
    List.ofFn (fun v : Fin C.s => b + 2 * (n + (v : ℕ))),
    List.ofFn (fun r => w308984 hL (rename (w249115 a n C.s b) (C.ρ r))),
    List.ofFn (fun c => List.ofFn fun l => w308984 hL (rename (w249115 a n C.s b)
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c))),
    List.ofFn (fun t => (w249115 a n C.s b (Sum.inr (w881442 t).1),
      w249115 a n C.s b (Sum.inr (w881442 t).2.1), w249115 a n C.s b (Sum.inr (w881442 t).2.2))))

lemma w705065 (hL : w173926) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (C : w624375 y n) (w881442) :
    (w897399 hL b C w881442).w083519 =
      (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
  rw [← List.ofFn_eq_map, List.ofFn_add]
  simp [w897399, w659906.w083519]

lemma w323384 (hL : w173926) (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : (w308984 hL f).w692196 B L = true := by
  classical
  have hm := (v281767 hL f).choose_spec.2
  simp only [v107705.w692196, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m w670618 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m w670618, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

lemma w122736 (a n s b : ℕ) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    w249115 a n s b v < a ∨ w249115 a n s b v ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  rcases v with i | u | v
  · exact Or.inl i.2
  · exact Or.inr (List.mem_map.2 ⟨Fin.castAdd s u, List.mem_finRange _, by simp [w249115]⟩)
  · exact Or.inr (List.mem_map.2 ⟨Fin.natAdd n v, List.mem_finRange _, by simp [w249115]⟩)

lemma w752491 (a n s b : ℕ) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    ∀ i ∈ (rename (w249115 a n s b) f).vars, i < a ∨ i ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact w122736 a n s b v

lemma w261880 (hL : w173926) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (hb : a + n < b) (C : w624375 y n) (w881442) :
    (w897399 hL b C w881442).v022429 a (a + n) = true := by
  classical
  have hG := w705065 hL b C w881442
  have hnd : ((List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ))).Nodup :=
    (List.nodup_finRange _).map fun k l h => Fin.ext (by simp at h; omega)
  simp only [w659906.v022429, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hG,
    decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [w897399]; omega
  · simp [w897399]
  · simp [w897399]
  · simp [w897399]
  · intro i hi
    refine ⟨?_, List.count_eq_one_of_mem hnd hi⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    omega
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact w323384 hL _ a _ fun i hi => by
      rw [hG]; exact w752491 a n C.s b _ i hi
  · intro col hcol p hp
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hcol
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact w323384 hL _ a _ fun i hi => by
      rw [hG]; exact w752491 a n C.s b _ i hi
  · intro t ht
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ht
    have h : ∀ v : Fin n ⊕ Fin C.s, w249115 a n C.s b (Sum.inr v) ∈
        (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
      intro v
      rcases w122736 a n C.s b (Sum.inr v) with h | h
      · rcases v with u | v <;> simp [w249115] at h <;> omega
      · exact h
    exact ⟨⟨h _, h _⟩, h _⟩

lemma w922939 (a n s b : ℕ) (v : Fin n ⊕ Fin s) :
    w249115 a n s b (Sum.inr v) = b + 2 * (finSumFinEquiv v : ℕ) := by
  rcases v with u | v <;> simp [w249115]

lemma w318722 (a n s b : ℕ) (hb : a ≤ b) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    w249115 a n s b v < b + 2 * (n + s) := by
  rcases v with i | u | v
  · have := i.2; simp only [w249115, Sum.elim_inl]; omega
  · have := u.2; simp only [w249115, Sum.elim_inr, Sum.elim_inl]; omega
  · have := v.2; simp only [w249115, Sum.elim_inr]; omega

lemma w045095 (a n s b : ℕ) (hb : a ≤ b)
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    rename (w249115 a n s b) f ∈ supported ℤ (Set.Iio (b + 2 * (n + s))) := by
  rw [mem_supported]
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact w318722 a n s b hb v

lemma w452401 (hL : w173926) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : w624375 y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (w249115 a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (w249115 a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (w881442 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s))
    (w631905 : ∀ t, C.x (w881442 t).2.1 * ζ t = C.x (w881442 t).1 - C.x (w881442 t).2.2) :
    ∀ q ∈ (w897399 hL b C w881442).w910599,
      w066001 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (w066001 q) = 0 := by
  classical
  have hab : a ≤ b := by omega
  have hι : ζ ∘ w249115 a n C.s b = Sum.elim y C.x := by
    funext v
    rcases v with i | v
    · exact hy i
    · exact hgen v
  have w994600 : ∀ f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval ζ (rename (w249115 a n C.s b) f) = aeval (Sum.elim y C.x) f := fun f => by
    rw [aeval_rename, hι]
  intro q hq
  simp only [w659906.w910599, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ((⟨i, hi, rfl⟩ | hq) | ⟨⟨r, w344810⟩, hr, ⟨⟨c, ci⟩, hc, rfl⟩⟩) | ⟨⟨t, w109547⟩, ht, rfl⟩
  · rw [w705065] at hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    set v := finSumFinEquiv.symm k
    have hk : (k : ℕ) = (finSumFinEquiv v : ℕ) := by simp [v]
    have h1 := hgen v
    have h2 := hinv v
    rw [w922939, ← hk] at h1 h2
    have hq : w066001 [(false, [b + 2 * (k : ℕ), b + 2 * (k : ℕ) + 1]), (true, [])] =
        X (b + 2 * (k : ℕ)) * X (b + 2 * (k : ℕ) + 1) - 1 := by
      simp [v107705.val, sub_eq_add_neg]
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (X_mem_supported.2 ?_)
      (X_mem_supported.2 ?_)) (Subalgebra.one_mem _), ?_⟩
    · have := k.2; simp only [Set.mem_Iio]; omega
    · have := k.2; simp only [Set.mem_Iio]; omega
    · simp only [map_sub, map_mul, aeval_X, map_one, h1, h2]
      rw [mul_inv_cancel₀ (C.ne v), sub_self]
  · simp only [w897399, List.mem_ofFn] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [w264803]
    exact ⟨w045095 a n C.s b hab _, by rw [w994600]; exact C.root r⟩
  · obtain ⟨-, hri, hrx⟩ := List.mem_zipIdx hr
    obtain ⟨-, hci, hcx⟩ := List.mem_zipIdx hc
    simp only [w897399, List.length_ofFn, zero_add] at hri hci
    simp only [w897399, Nat.sub_zero, List.getElem_ofFn] at hrx hcx
    set R : Fin C.s := ⟨w344810, hri⟩
    set w189078 : Fin C.s := ⟨ci, hci⟩
    set ι := w249115 a n C.s b
    set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
    set S : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ :=
      ∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ R) * (C.inv * M.adjugate l w189078)
    have hδ : w066001 (if w344810 = ci then [(false, [])] else []) = if R = w189078 then 1 else 0 := by
      by_cases h : w344810 = ci
      · have : R = w189078 := Fin.ext h
        simp [h, this, v107705.val]
      · have : R ≠ w189078 := fun e => h (congrArg Fin.val e)
        simp [h, this, v107705.val]
    have hq : w066001 ((v107705.v580090 ((w897399 hL b C w881442).2.1.map fun l => r.v187407 l) c).v121055
        (if w344810 = ci then [(false, [])] else [])) = rename ι S - if R = w189078 then 1 else 0 := by
      rw [w520828 hL, hδ, hrx, hcx]
      simp only [w897399, List.map_ofFn]
      rw [w271089 hL]
      simp only [S, map_sum, map_mul]
      refine congrArg (· - _) (Finset.sum_congr rfl fun l _ => ?_)
      simp only [Function.comp_apply, w991038 hL, w264803]
      rw [← pderiv_rename (w716127 a n C.s b hab)]
      rfl
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (w045095 a n C.s b hab S) ?_, ?_⟩
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · rw [map_sub, w994600, w141888 C R w189078]
      split_ifs <;> simp
  · obtain ⟨-, hti, hx⟩ := List.mem_zipIdx ht
    simp only [w897399, List.length_ofFn, zero_add] at hti
    simp only [w897399, Nat.sub_zero, List.getElem_ofFn] at hx
    rw [hx]
    dsimp only
    set T : Fin (a + n + 1) := ⟨w109547, hti⟩
    set ι := w249115 a n C.s b
    have hq : w066001 [(false, [ι (Sum.inr (w881442 T).2.1), w109547]), (true, [ι (Sum.inr (w881442 T).1)]),
        (false, [ι (Sum.inr (w881442 T).2.2)])] = X (ι (Sum.inr (w881442 T).2.1)) * X w109547 -
          X (ι (Sum.inr (w881442 T).1)) + X (ι (Sum.inr (w881442 T).2.2)) := by
      simp [v107705.val]
      ring
    rw [hq]
    have hlt : ∀ v, ι v ∈ Set.Iio (b + 2 * (n + C.s)) := fun v => w318722 a n C.s b hab v
    refine ⟨Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _
      (X_mem_supported.2 (hlt _)) (X_mem_supported.2 ?_)) (X_mem_supported.2 (hlt _)))
      (X_mem_supported.2 (hlt _)), ?_⟩
    · simp only [Set.mem_Iio]; omega
    · have h := w631905 T
      simp only [map_add, map_sub, map_mul, aeval_X, hgen, ι]
      have : ζ w109547 = ζ (T : ℕ) := rfl
      rw [this, h]
      ring

lemma w674544 (hL : w173926) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : w624375 y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (w249115 a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (w249115 a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (w631905 : ∀ t : Fin (a + n + 1), ∃ i j k, C.x j * ζ t = C.x i - C.x k) :
    ∃ CC : w659906,
      CC.w083519 = (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) ∧
      CC.v022429 a (a + n) = true ∧ ∀ q ∈ CC.w910599,
        w066001 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (w066001 q) = 0 := by
  choose i j k w459279 using w631905
  refine ⟨w897399 hL b C fun t => (i t, j t, k t), w705065 hL b C _,
    w261880 hL b hb C _, w452401 hL a n b ζ y hy C hb hgen hinv _ w459279⟩

end w360321

end w439130.V.w052580.w033809
