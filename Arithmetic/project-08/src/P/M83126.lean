module
public import P.M09629
public import P.M52602
public import P.M49272
public import P.M39503

@[expose] public section

noncomputable section

namespace w387988.w897473

open NumberField Module Polynomial IntermediateField w439130.V Finset

namespace w372175

section w405624

variable {R F : Type} [Field R] [Field F] (z : v294081 R F)

private theorem w557432 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [v294081.val, h]

private theorem v854966 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem v939105 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem v286949 {a : R} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [w557432 z ha, w557432 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem v082918 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∑ i ∈ s, f i ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z.A.zero_mem, by simpa using v767216 z⟩
  | insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨z.A.add_mem hi' h'.1, by rw [v854966 z hi' h'.1, h'.2]⟩

end w405624

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def w799181 (z : v294081 R F) (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c)
    {L : ℕ} (S : v100803 F M L) : v100803 R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by rw [v767216]; exact S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by rw [v511997]; exact S.one_mem⟩
  neg_mem α ρ l a ha := ⟨z.A.neg_mem ha.1, by rw [v286949 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, by rw [v854966 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, by rw [v939105 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have h := hc ((j : ℚ)⁻¹ : F)
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ h.1, ?_⟩
    rw [e, h.2]
    simpa using S.inv_mem j hj

end Pullback

section w603376

private theorem w414711 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)
    (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : δ^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem w823019 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) {c : A} (hc : δ c = 0) (n : ℕ) (u : A) : δ^[n] (u * c) = δ^[n] u * c := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc, smul_zero, zero_add,
      smul_eq_mul, mul_comm c, ih]

private theorem w715117 {R M : Type} [Field R] [CharZero R] {L : ℕ} (S : v100803 R M L) {j : ℕ}
    (hj : j ≤ L) : (j.factorial : R)⁻¹ ∈ S.V 0 0 j := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih =>
    have h1 := S.inv_mem (j + 1) hj
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    simpa using h

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {M : Type} [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M))

private theorem w923561 (l : M) {u : P.L} (hu : u ∈ P.v121055 (Set.range Sum.inl)) :
    P.pd (.inr l) u = 0 := by
  induction hu using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hu
    rw [P.w981607]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ _
  | add u v _ _ hu w573381 => rw [map_add, hu, w573381, add_zero]
  | inv u _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul u v _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

private theorem w218766 (i : M) (f : K) (r : ℕ) :
    (P.pd (.inr i))^[r] (P.x (.inr i) f) = P.x (.inr i) ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.w981607, ↓reduceIte]

private theorem w621202 (a j : 𝓑.v185394) :
    v239065 P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j := by
  simp only [v239065, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, P.w981607,
    Sum.inl.injEq, 𝓑.w308399, map_one]
  simp

private theorem w232846 (l : M) (j : 𝓑.v185394) (n : ℕ) :
    (P.pd (.inr l))^[n] (v688224 P l j) = ∑ a, P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) *
      (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j := by
  rw [v688224, w414711]
  refine sum_congr rfl fun a _ => ?_
  rw [w621202, w823019 _ (w923561 P l (w855826.w171855 P a j)), v821038,
    w218766]

end w603376

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {y : K} {H : ℝ}
  {q : 𝓑.v185394 → v566686 F K} {M : Type} [DecidableEq M] {x : M → v566686 F K} {P : v499093 𝓑.D (𝓑.v185394 ⊕ M)}
  {z : v294081 P.L F}

private theorem w973594 (hPl : ∀ j, w712604 𝓑 y H (q j)) (j : 𝓑.v185394) (b : 𝓑.v185394) : 𝓑.s b ∈ (q j).1 := by
  have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hd := ((hPl j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private theorem w386523 (hPl : ∀ j, w712604 𝓑 y H (q j)) (hN : w342859 𝓑 q) (hz : w112320 P z (Sum.elim q x))
    (a j : 𝓑.v185394) : (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j ∈ z.A ∧
      z.val ((Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j) = w733991 𝓑 q a j := by
  have hm : ∀ j b, v821038 P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (w973594 hPl j b)).1
  let N : Matrix 𝓑.v185394 𝓑.v185394 z.A := Matrix.of fun j b => ⟨v821038 P (.inl j) b, hm j b⟩
  have hN' : (Matrix.of fun j b => v821038 P (.inl j) b) = z.A.subtype.mapMatrix N := by
    ext
    rfl
  have hV : z.φ.mapMatrix N = Matrix.of fun j b => v080867 (q j) (𝓑.s b) := by
    ext j b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    show z.φ ⟨v821038 P (.inl j) b, hm j b⟩ = _
    rw [← w557432 z (hm j b)]
    exact (hz.mem (.inl j) _ (w973594 hPl j b)).2
  have w672845 : z.φ N.det = (Matrix.of fun j b => v080867 (q j) (𝓑.s b)).det := by
    rw [RingHom.map_det, hV]
  have w143579 : (N.det : P.L) ∈ z.A := N.det.2
  have w579870 : z.val (N.det : P.L) ≠ 0 := by
    rw [w557432 z w143579]
    exact w672845 ▸ hN.2.2
  have w713276 : (N.det : P.L) ≠ 0 := fun h => w579870 (by rw [h, v767216])
  have w983910 : (N.det : P.L)⁻¹ ∈ z.A := hz.inv _ w143579 w579870
  have w684189 : z.val ((N.det : P.L)⁻¹) = (z.φ N.det)⁻¹ := by
    have h1 : z.val ((N.det : P.L)⁻¹ * N.det) = 1 := by rw [inv_mul_cancel₀ w713276]; exact v511997 z
    rw [v939105 z w983910 w143579, w557432 z w143579] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hentry : (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j = (N.det : P.L)⁻¹ * (N.adjugate a j : P.L) := by
    rw [hN', Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rfl
  have w066575 : (N.adjugate a j : P.L) ∈ z.A := (N.adjugate a j).2
  rw [hentry]
  refine ⟨z.A.mul_mem w983910 w066575, ?_⟩
  rw [v939105 z w983910 w066575, w684189, w557432 z w066575, w733991, Matrix.inv_def, ← hV,
    ← RingHom.map_adjugate, ← RingHom.map_det, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    smul_eq_mul, Ring.inverse_eq_inv']

end Values

private theorem v824598 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : v100803 R M L) {a : R}
    {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') :
    a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem w228124 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (w497603 : w189488)
    (O : v566686 F K) {ι : Type} (s : Finset ι) (f : ι → K) (c : ι → F) (hf : ∀ i, f i ∈ O.1) :
    v080867 O (∑ i ∈ s, f i * algebraMap F K (c i)) = ∑ i ∈ s, v080867 O (f i) * c i := by
  obtain ⟨φ, hφ, hc, -⟩ := (w497603 F K).1 O
  have hmem : ∑ i ∈ s, f i * algebraMap F K (c i) ∈ O.1 := sum_mem fun i _ => mul_mem (hf i) (O.2.1 _)
  have e : (⟨_, hmem⟩ : O.1) = ∑ i ∈ s, (⟨f i, hf i⟩ : O.1) * ⟨algebraMap F K (c i), O.2.1 _⟩ := by
    ext
    simp
  rw [← hφ ⟨_, hmem⟩, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ, hφ, hc]

end w372175

open w372175 in
theorem w937286 : w372175 := by
  intro w497603 w079452 F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y e Φ hPl hN hΓ hx hz hT he hΦ l n a b w607361
  classical
  let S' := w799181 z hz.const S
  change Φ.v915987 (Y.v798554 l n) a b ∈ S'.V _ _ _
  have w453135 : ∀ {f : K}, f ∈ Γ → ∀ r : ℕ, (⇑𝓑.D)^[r] f ∈ (x l).1 := by
    intro f hf r
    induction r with
    | zero => exact (hT.deriv l f hf).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hx l _ ih
  have w197245 : ∀ {f : K}, f ∈ Γ → ∀ {r : ℕ}, r ≤ L →
      P.x (.inr l) ((⇑𝓑.D)^[r] f) ∈ S'.V (Pi.single l (r : ℤ)) 1 0 := by
    intro f hf r hr
    obtain ⟨hA, w573381⟩ := hz.mem (.inr l) _ (w453135 hf r)
    exact ⟨hA, by rw [w573381]; exact (hT.deriv l f hf).2 r hr⟩
  have hcst : ∀ {c : F}, w678170 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv l _ hf).2 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, ((w497603 F K).1 (x l)).choose_spec.2.1 c] at h
    simpa using h
  have w313712 : (1 : P.L) ∈ S'.V (Pi.single l 1) 1 0 := by
    have h := w197245 hΓ.1 (r := 1) (by omega)
    simpa [𝓑.w308399] using h
  have hK : ∀ j, Φ.v915987 (Y.kernel (.inl j)) a b ∈ S'.V 0 1 0 := by
    intro j
    rw [hΦ]
    obtain ⟨φ, hφ, hc, hinv⟩ := (w497603 F K).1 (q j)
    have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
    have hE : algebraMap F K (e : F) ∈ (q j).1 := (q j).2.1 _
    have hden : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem hE ht
    have w672845 : v080867 (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
      have e1 : (⟨_, hden⟩ : (q j).1) = ⟨_, hE⟩ - ⟨𝓑.t, ht⟩ := rfl
      rw [← hφ ⟨_, hden⟩, e1, map_sub, hφ, hφ, hc]
      exact sub_ne_zero.2 (hN.2.1 j e he).symm
    have hnum : ∑ l', 𝓑.dual l' * algebraMap F K ((𝓑.table l' b a).eval (e : F)) ∈ (q j).1 :=
      sum_mem fun l' _ => mul_mem ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l', rfl⟩)))).1 ((q j).2.1 _)
    have hf : w817329 𝓑 e a b ∈ (q j).1 := by
      rw [w817329, div_eq_mul_inv]
      exact mul_mem hnum (hinv _ w672845)
    obtain ⟨hA, w573381⟩ := hz.mem (.inl j) _ hf
    refine ⟨hA, ?_⟩
    rw [w573381]
    exact hcst (Or.inl ⟨j, _, Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)), rfl⟩)
  have w217862 : ∀ j, (P.pd (.inr l))^[n] (v688224 P l j) ∈ S'.V (Pi.single l (n : ℤ)) 1 0 := by
    intro j
    rw [w232846]
    have hs : ∀ a', (⇑𝓑.D)^[n] (𝓑.s a') ∈ (x l).1 := fun a' => w453135 (hΓ.2.2.1 a') n
    have w220495 : ∀ a', P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) ∈ z.A ∧
        z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a'))) = v080867 (x l) ((⇑𝓑.D)^[n] (𝓑.s a')) :=
      fun a' => hz.mem (.inr l) _ (hs a')
    have hmem : ∀ a' ∈ (univ : Finset 𝓑.v185394), P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a' j ∈ z.A :=
      fun a' _ => z.A.mul_mem (w220495 a').1 (w386523 hPl hN hz a' j).1
    obtain ⟨hsA, w401429⟩ := v082918 z _ _ hmem
    refine ⟨hsA, ?_⟩
    rw [w401429]
    have w862710 : (⇑𝓑.D)^[n] (w363733 𝓑 q j) =
        ∑ a', (⇑𝓑.D)^[n] (𝓑.s a') * algebraMap F K (w733991 𝓑 q a' j) := by
      rw [w363733, w414711]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_comm, w823019 _ (Derivation.map_algebraMap _ _)]
    have w107972 : ∑ a', z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a' j) = v080867 (x l) ((⇑𝓑.D)^[n] (w363733 𝓑 q j)) := by
      rw [w862710, w228124 w497603 (x l) _ _ _ hs]
      refine sum_congr rfl fun a' _ => ?_
      rw [v939105 z (w220495 a').1 (w386523 hPl hN hz a' j).1, (w220495 a').2, (w386523 hPl hN hz a' j).2]
    rw [w107972]
    exact (hT.deriv l _ (hΓ.2.2.2.1 j).1).2 n (by omega)
  have hentry := congrFun (congrFun (w439130.w843312.w349655 F K 𝓑 M P Y e Φ l n) a) b
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Rat.smul_def]
  push_cast
  have hsplit : (P.pd (.inr l))^[n] (Φ.v915987 (Y.kernel (.inr l)) a b) -
      ∑ j, (P.pd (.inr l))^[n] (v688224 P l j) * Φ.v915987 (Y.kernel (.inl j)) a b =
      (P.pd (.inr l))^[n] (Φ.v915987 (Y.kernel (.inr l)) a b) * 1 +
        -∑ j, (P.pd (.inr l))^[n] (v688224 P l j) * Φ.v915987 (Y.kernel (.inl j)) a b * 1 := by
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hA : (P.pd (.inr l))^[n] (Φ.v915987 (Y.kernel (.inr l)) a b) * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.v185394) := by
    rw [hΦ, w218766]
    exact v824598 S' (S'.mul_mem _ _ _ _ _ _ _ _ (w197245 (hΓ.2.2.2.2.1 e he a b) (r := n) (by omega)) w313712)
      (Pi.single_add l _ _).symm (by norm_num) (by omega)
  have hB : ∑ j, (P.pd (.inr l))^[n] (v688224 P l j) * Φ.v915987 (Y.kernel (.inl j)) a b * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.v185394) := by
    have h := (w079452 P.L M L S').1 𝓑.v185394 univ
      (fun j => (P.pd (.inr l))^[n] (v688224 P l j) * Φ.v915987 (Y.kernel (.inl j)) a b * 1)
      (Pi.single l (n : ℤ) + 0 + Pi.single l 1) 3 0 (Fintype.card 𝓑.v185394)
      (by rw [card_univ]; exact (Nat.lt_two_pow_self).le)
      (fun j _ => v824598 S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ (w217862 j) (hK j)) w313712)
        rfl (by norm_num) le_rfl)
    exact v824598 S' h (by rw [add_zero, ← Pi.single_add]) le_rfl (by omega)
  have hsum := S'.add_mem _ _ _ _ _ hA (S'.neg_mem _ _ _ _ hB)
  have hfac := w715117 S' (j := n) (by omega)
  exact v824598 S' (S'.mul_mem _ _ _ _ _ _ _ _ hfac hsum) (zero_add _) (by norm_num) (by omega)

end w387988.w897473
