module
public import P.M99216

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

section Ball
variable {F : Type} [Field F]

private def w839741 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private theorem w152223 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {L n : ℕ}
    (hL : w (L.factorial : F) = 1) (hn : n ≤ L) : w (n.factorial : F) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hn
  have h1 : w (n.factorial : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  have h2 : w (c : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  rw [hc, Nat.cast_mul, map_mul] at hL
  nlinarith [w.nonneg (n.factorial : F), w.nonneg (c : F)]

end Ball

section w062003
variable {A : Type} [CommRing A]

private theorem w406140 {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)

private theorem w584397 {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) (i j : n) : M.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine w406140 S _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact h _ _

private theorem w963052 {k : Type} [CommRing k] [Algebra k A] (δ : Derivation k A A)
    (s : Set A) (hs : ∀ a ∈ s, δ a ∈ Subring.closure s) :
    ∀ a ∈ Subring.closure s, δ a ∈ Subring.closure s := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def w341520 {σ : Type} (S : Subring A) : Subring (MvPolynomial σ A) :=
  (MvPolynomial.map S.subtype).range

private theorem w510099 {σ : Type} (S : Subring A) (p : MvPolynomial σ A) :
    p ∈ w341520 S ↔ ∀ β, p.coeff β ∈ S := by
  classical
  unfold w341520
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h β
    by_cases hβ : p.coeff β = 0
    · rw [hβ]; exact S.zero_mem
    · obtain ⟨c, hc⟩ := h (MvPolynomial.coeff_mem_coeffs β hβ)
      rw [← hc]; exact c.2
  · intro h c hc
    obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact ⟨⟨_, h β⟩, rfl⟩

private theorem w710675 {σ : Type} (S : Subring A) (β : σ →₀ ℕ) {c : A}
    (hc : c ∈ S) : MvPolynomial.monomial β c ∈ w341520 (σ := σ) S :=
  (w510099 S _).2 fun γ => by
    classical
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hc
    · exact S.zero_mem

end w062003

section Point
variable {F L : Type} [Field F] [Field L]

private theorem w566193 (z : v294081 L F) : z.val 0 = 0 := by
  unfold v294081.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private theorem w527960 (z : v294081 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  unfold v294081.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private theorem w107278 {σ : Type} (z : v294081 L F) (p : MvPolynomial σ L)
    (γ : σ →₀ ℕ) :
    (w953457 z p).coeff γ = z.val (p.coeff γ) := by
  classical
  rw [w953457, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, w566193]

private theorem w636921 (z : v294081 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have := w527960 z (⟨a, ha⟩ - ⟨b, hb⟩)
  rw [map_sub, ← w527960 z ⟨a, ha⟩, ← w527960 z ⟨b, hb⟩] at this
  exact this

private theorem w533190 (z : v294081 L F) (n : ℕ) : z.val (n : L) = n := by
  have := w527960 z (n : z.A)
  rw [map_natCast] at this
  simpa using this

private theorem w837355 (z : v294081 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a : L}
    (ha : a ∈ z.A) (h0 : z.val a ≠ 0) : a⁻¹ ∈ z.A ∧ z.val a⁻¹ = (z.val a)⁻¹ := by
  have hi := hinv a ha h0
  refine ⟨hi, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (w566193 z)
  have hm : z.φ (⟨a⁻¹, hi⟩ * ⟨a, ha⟩) = 1 := by
    rw [← map_one z.φ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ ha0)
  rw [map_mul, ← w527960 z ⟨a⁻¹, hi⟩, ← w527960 z ⟨a, ha⟩] at hm
  exact eq_inv_of_mul_eq_one_left hm

private theorem w426080 {n : Type} [Fintype n] [DecidableEq n] (z : v294081 L F)
    (M : Matrix n n L) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M₀ : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have w140021 : M = M₀.map z.A.subtype := by ext i j; rfl
  have hd : M.det = z.A.subtype M₀.det := by
    rw [w140021, RingHom.map_det]; rfl
  refine ⟨hd ▸ (M₀.det).2, ?_⟩
  rw [hd]
  change z.val ((M₀.det : z.A) : L) = _
  rw [w527960, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (w527960 z (M₀ i j)).symm

private def w147361 (z : v294081 L F) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    Subring L :=
  ((w839741 w hw).comap z.φ).map z.A.subtype

private theorem w179715 (z : v294081 L F) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    {a : L} (ha : a ∈ z.A) (h : w (z.val a) ≤ 1) : a ∈ w147361 z w hw :=
  ⟨⟨a, ha⟩, by
    change w (z.φ ⟨a, ha⟩) ≤ 1
    rw [← w527960]; exact h, rfl⟩

private theorem w229932 (z : v294081 L F) {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {a : L} (ha : a ∈ w147361 z w hw) : w (z.val a) ≤ 1 := by
  obtain ⟨b, hb, rfl⟩ := ha
  change w (z.val (b : L)) ≤ 1
  rw [w527960]
  exact hb

end Point

section Flow
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K}

private def w808270 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) : Set P.L :=
  {a | ∃ j b, ∃ k : ℕ, a = P.x (.inl j) (𝓑.D^[k] (𝓑.s b))} ∪ {a | ∃ j, a = P.x (.inl j) 𝓑.t}

private def w394297 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (L : ℕ) : Set P.L :=
  w808270 P ∪ {a | ∃ j, ∃ e ≤ Fintype.card 𝓑.v185394, a = ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹} ∪
    {((Matrix.of fun j b => v821038 P (.inl j) b).det)⁻¹} ∪
      {a | ∃ n ≤ L, a = ((n.factorial : ℕ) : P.L)⁻¹}

private theorem w373249 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (i j : 𝓑.v185394) (f : K) :
    P.pd (.inl i) (P.x (.inl j) f) = if i = j then P.x (.inl i) (𝓑.D f) else 0 := by
  rw [P.w981607]
  simp only [Sum.inl.injEq]

private theorem w072067 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (i : 𝓑.v185394) :
    ∀ a ∈ Subring.closure (w808270 P), P.pd (.inl i) a ∈ Subring.closure (w808270 P) := by
  refine w963052 _ _ fun a ha => ?_
  rcases ha with ⟨j, b, k, rfl⟩ | ⟨j, rfl⟩
  · rw [w373249]
    split_ifs
    · rw [← Function.iterate_succ_apply' 𝓑.D]
      exact Subring.subset_closure (Or.inl ⟨i, b, k + 1, rfl⟩)
    · exact zero_mem _
  · rw [w373249]
    split_ifs
    · rw [𝓑.w308399, map_one]
      exact one_mem _
    · exact zero_mem _

private theorem w791698 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) :
    (Matrix.of fun j b => v821038 P (.inl j) b).det ∈ Subring.closure (w808270 P) :=
  w406140 _ _ fun j b => Subring.subset_closure (Or.inl ⟨j, b, 0, rfl⟩)

private theorem w479178 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (L : ℕ) (i : 𝓑.v185394) :
    ∀ a ∈ Subring.closure (w394297 P L),
      P.pd (.inl i) a ∈ Subring.closure (w394297 P L) := by
  have hsub : Subring.closure (w808270 P) ≤ Subring.closure (w394297 P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  refine w963052 _ _ fun a ha => ?_
  rcases ha with ((ha | ⟨j, e, he, rfl⟩) | rfl) | ⟨n, -, rfl⟩
  · exact hsub (w072067 P i a (Subring.subset_closure ha))
  · have hu : ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ ∈ Subring.closure (w394297 P L) :=
      Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, e, he, rfl⟩)))
    have hx : P.pd (.inl i) (P.x (.inl j) 𝓑.t) ∈ Subring.closure (w394297 P L) :=
      hsub (w072067 P i _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)))
    rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, zero_sub, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (neg_mem hx)
  · have hu : ((Matrix.of fun j b => v821038 P (.inl j) b).det)⁻¹ ∈ Subring.closure (w394297 P L) :=
      Subring.subset_closure (Or.inl (Or.inr rfl))
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (hsub (w072067 P i _ (w791698 P)))
  · rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
    exact zero_mem _

end Flow

section Main
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K}

private theorem w479869 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (L : ℕ) (a : 𝓑.v185394) {r : P.L}
    (hr : r ∈ Subring.closure (w394297 P L)) : v239065 P a r ∈ Subring.closure (w394297 P L) := by
  have hsub : Subring.closure (w808270 P) ≤ Subring.closure (w394297 P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  unfold v239065
  have happ : ∀ (s : Finset 𝓑.v185394) (f : 𝓑.v185394 → Derivation F P.L P.L),
      (∑ j ∈ s, f j) r = ∑ j ∈ s, f j r := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]
  rw [happ]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine mul_mem (mul_mem (Subring.subset_closure (Or.inl (Or.inr rfl))) (hsub ?_))
    (w479178 P L j r hr)
  have w573381 : ∀ j b, (Matrix.of fun j b => v821038 P (.inl j) b) j b ∈ Subring.closure (w808270 P) :=
    fun j b => Subring.subset_closure (show P.x (.inl j) (𝓑.D^[0] (𝓑.s b)) ∈ w808270 P from
      Or.inl ⟨j, b, 0, rfl⟩)
  exact w584397 _ _ w573381 _ _

private theorem w845211 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (L : ℕ)
    {p : MvPolynomial 𝓑.v185394 P.L} (hp : p ∈ w341520 (Subring.closure (w394297 P L))) :
    w181392 P p ∈ w341520 (Subring.closure (w394297 P L)) := by
  unfold w181392
  refine Subring.sum_mem _ fun a _ => mul_mem ?_ (Subring.sum_mem _ fun β _ => ?_)
  · exact w710675 _ _ (one_mem _)
  · exact w710675 _ _ (w479869 P L a ((w510099 _ _).1 hp β))

private theorem w040578 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (L : ℕ) {f : P.L}
    (hf : f ∈ Subring.closure (w394297 P L)) {m : ℕ} (hm : m ≤ L) :
    w593185 P f m ∈ w341520 (Subring.closure (w394297 P L)) := by
  unfold w593185
  rw [MvPolynomial.smul_eq_C_mul]
  refine mul_mem ?_ ?_
  · rw [MvPolynomial.C_apply]
    exact w710675 _ _ (Subring.subset_closure (Or.inr ⟨m, hm, rfl⟩))
  · induction m with
    | zero =>
      rw [Function.iterate_zero_apply, MvPolynomial.C_apply]
      exact w710675 _ _ hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact w845211 P L (ih (by omega))

private theorem w285539 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (L : ℕ) (e : ℕ) :
    v597120 P e / v597120 P 0 ∈ Subring.closure (w394297 P L) := by
  have hx : ∀ j, P.x (.inl j) 𝓑.t ∈ Subring.closure (w394297 P L) := fun j =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
  unfold v597120
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine mul_mem (Subring.prod_mem _ fun j _ => sub_mem (natCast_mem _ _) (hx j))
    (Subring.prod_mem _ fun j _ => Subring.subset_closure ?_)
  exact Or.inl (Or.inl (Or.inr ⟨j, 0, Nat.zero_le _, rfl⟩))

private theorem w422128 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (L e : ℕ) {D : ℕ}
    (hD : 4 * D ≤ L) (β : 𝓑.v185394 →₀ ℕ) :
    (w470916 P e D).coeff β ∈ Subring.closure (w394297 P L) := by
  refine (w510099 _ _).1 ?_ β
  unfold w470916 w167561
  refine w406140 _ _ fun i j => ?_
  simp only [Matrix.of_apply]
  exact w040578 P L (w285539 P L e) (by have := i.isLt; have := j.isLt; omega)

end Main

private theorem w487507 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : v354052 F K} {y : K} {H : ℝ} {O : v566686 F K} (hO : w712604 𝓑 y H O) (b : 𝓑.v185394)
    (k : ℕ) : 𝓑.D^[k] (𝓑.s b) ∈ O.1 := by
  induction k with
  | zero =>
    have ht := (hO.2.2 𝓑.t (Or.inl rfl)).1
    have hd := (hO.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
    rw [Function.iterate_zero_apply]
    exact mul_mem (pow_mem ht _) hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hO.1 _ ih

theorem w202924 : w935818 := by
  intro F K _ _ _ _ 𝓑 y H q P z w L hPl hN hE hw hL w197245 hvt hinv w557112 e he D β hD
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = v080867 (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  have htm : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have w387345 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => w487507 (hPl j) b 0
  have hgen : w394297 P L ⊆ w147361 z w hw := by
    rintro a ((((⟨j, b, k, rfl⟩ | ⟨j, rfl⟩) | ⟨j, c, hc, rfl⟩) | rfl) | ⟨n, hn, rfl⟩)
    · obtain ⟨h1, h2⟩ := hmem j _ (w487507 (hPl j) b k)
      exact w179715 z hw h1 (h2 ▸ w197245 j b k)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      exact w179715 z hw h1 (h2 ▸ hvt j)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      have hs : (c : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := sub_mem (natCast_mem _ _) h1
      have w573381 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) = (c : F) - v080867 (q j) 𝓑.t := by
        rw [w636921 z (natCast_mem _ _) h1, w533190, h2]
      have h0 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) ≠ 0 := by
        rw [w573381]
        exact sub_ne_zero.2 (hN.2.1 j c hc).symm
      obtain ⟨h3, h4⟩ := w837355 z hE.inv hs h0
      exact w179715 z hw h3 (by rw [h4, w573381]; exact hinv j c hc)
    · have w023342 : ∀ j b, (Matrix.of fun j b => v821038 P (.inl j) b) j b ∈ z.A :=
        fun j b => (hmem j _ (w387345 j b)).1
      obtain ⟨w110546, w469865⟩ := w426080 z _ w023342
      have w428092 : (Matrix.of fun j b => v821038 P (.inl j) b).map z.val =
          Matrix.of fun j b => v080867 (q j) (𝓑.s b) := by
        ext j b
        simp only [Matrix.map_apply, Matrix.of_apply, v821038]
        exact (hmem j _ (w387345 j b)).2
      rw [w428092] at w469865
      have h0 : z.val (Matrix.of fun j b => v821038 P (.inl j) b).det ≠ 0 := by
        rw [w469865]; exact hN.2.2
      obtain ⟨h3, h4⟩ := w837355 z hE.inv w110546 h0
      exact w179715 z hw h3 (by rw [h4, w469865]; exact w557112)
    · have h1 : ((n.factorial : ℕ) : P.L) ∈ z.A := natCast_mem _ _
      have h0 : z.val ((n.factorial : ℕ) : P.L) ≠ 0 := by
        rw [w533190]
        exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      obtain ⟨h3, h4⟩ := w837355 z hE.inv h1 h0
      refine w179715 z hw h3 ?_
      rw [h4, w533190, map_inv₀, w152223 w hw hL hn, inv_one]
  rw [w107278]
  exact w229932 z hw
    ((Subring.closure_le.2 hgen) (w422128 P L e hD β))

end w387988.w897473
