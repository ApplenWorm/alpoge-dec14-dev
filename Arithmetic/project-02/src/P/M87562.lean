module
public import P.M24853
public import P.M94007
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944
open Module MvPolynomial w439130.V.w618655 w793169 w870462.w485000

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.w126505 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem w195268 {σ : Type} {m m' : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 m P) (h : m ≤ m') :
    v992012 m' P :=
  (w951798 σ σ m m' P 0).1 h hP

private theorem w968506 {τ L : Type} [CommRing L] {y : τ → L} {x : L} {m m' : ℕ} (h : m ≤ m')
    (hx : w854558 m y x) : w854558 m' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w195268 hb h, he⟩

private theorem w568469 {τ L : Type} [CommRing L] (y : τ → L) {m : ℕ} (hm : 1 ≤ m) : w854558 m y 0 :=
  ⟨X none, X_ne_zero _, w195268 ((w951798 (Option τ) τ 1 1 0 0).2.2.1 none) hm, by simp⟩

private theorem w388451 (hΦ : Φ.w534570 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hT : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private theorem w804391 (hΦ : Φ.w534570 g c U T) : Φ.n ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := by
    intro i j hij
    have h := ha i j
    rw [← hij, ha i i, if_pos rfl] at h
    by_contra w713276
    rw [if_neg w713276] at h
    exact one_ne_zero h
  have h := Fintype.card_le_of_injective a hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have := hΦ.2.1
  omega

private theorem w410273 (hΦ : Φ.w534570 g c U T) (i : Fin Φ.n) {m : ℕ} (hm : g ≤ m) (t : U ⊕ T) :
    w854558 m (w970900 c U ξ T) (Φ.D i (w970900 c U ξ T t)) := by
  cases t with
  | inl j =>
    have h : Φ.D i (w970900 c U ξ T (Sum.inl j)) = 0 := Derivation.map_algebraMap _ _
    rw [h]
    exact w568469 _ (by have := hΦ.2.1; omega)
  | inr t => exact w968506 hm ((hΦ.2.2.2.2.2.2 t).2 i)

private theorem w245607 {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1))
    {m : ℕ} (hm : 2 ≤ m) : w913216 m ξ (ξ l / ξ b) ∧ w913216 m ξ (w185648 ξ b β l) := by
  have hX : ∀ i, v992012 m (X i : MvPolynomial (Fin (r + 1)) ℤ) := fun i =>
    w195268 ((w951798 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 i) (by omega)
  have w477127 : v992012 m (X b + X l : MvPolynomial (Fin (r + 1)) ℤ) :=
    w195268 ((w951798 (Fin (r + 1)) (Fin (r + 1)) 1 1 (X b) (X l)).2.2.2.2.2.1
      ((w951798 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 b)
      ((w951798 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 l)) hm
  have hq : w913216 m ξ (ξ l / ξ b) :=
    ⟨X l, X b, hX l, hX b, by simpa using hb, by rw [aeval_X, aeval_X]; field_simp⟩
  refine ⟨hq, ?_⟩
  unfold w185648
  cases h : β l with
  | false => exact hq
  | true =>
    refine ⟨X b + X l, X b, w477127, hX b, by simpa using hb, ?_⟩
    simp only [map_add, aeval_X, cond_true]
    field_simp

private theorem v708517 (hG : w767388 G) (g : ℕ) : (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g ≤ G^[3] g := by
  set A := (g + 2) ^ (g + 2) with w948971
  have hA : A ≤ G g := hG.2 g
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  have h1 : 2 ^ (g + 1) + 1 ≤ A := by
    have h4 : 2 ^ (g + 2) ≤ A := Nat.pow_le_pow_left (by omega) _
    have h5 := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)] at h4
    omega
  have h2 : (g + 1) ^ (g + 1) ≤ A :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : g * g ≤ A := by
    have w911673 : g * g ≤ (g + 2) ^ 2 := by nlinarith
    exact w911673.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g
        = (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * (g * g) := by ring
    _ ≤ A ^ A * A := Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hA1 h2)) h3
    _ = A ^ (A + 1) := by ring
    _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G A := hG.2 A
    _ ≤ G (G g) := hG.1 hA
    _ ≤ G^[3] g := hG.w324033 (i := 2) (j := 3) (by norm_num) le_rfl

private def w621787 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval v).toRingHom

private theorem w817282 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (w621787 v H).eval x = aeval (fun o : Option σ => o.elim x v) H := by
  unfold w621787
  rw [Polynomial.eval_map]
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [map_intCast, aeval_C, algebraMap_int_eq, eq_intCast]
    exact map_intCast (Polynomial.eval₂RingHom _ x) a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some s => simp [optionEquivLeft_X_some]

private theorem w639008 {σ : Type} {v : σ → K} (w573381 : AlgebraicIndependent ℚ v)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : w621787 v H ≠ 0 := by
  have hinj : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change aeval v p = 0 at hp
    rw [← aeval_map_algebraMap ℚ] at hp
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [w573381.eq_zero_of_aeval_eq_zero _ hp, map_zero])
  unfold w621787
  rw [Ne, Polynomial.map_eq_zero_iff hinj]
  exact fun h => hH ((optionEquivLeft ℤ σ).injective (by rw [h, map_zero]))

private theorem w190060 {σ : Type} (v : σ → K) {H : MvPolynomial (Option σ) ℤ} {e : ℕ}
    (hH : v992012 e H) : (w621787 v H).natDegree ≤ e :=
  Polynomial.natDegree_map_le.trans
    ((w951798 σ σ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hH).1

abbrev w206550 (g : ℕ) (Φ : ω.w126505 o ξ) (c : γ → k) (U : Finset γ) (T : Finset (Fin (r + 1))) : Type :=
  {β : K × Fin Φ.n // w854558 g (w970900 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0}

theorem w664392 (hG : w767388 G) (hΦ : Φ.w534570 g c U T) :
    Finite (w206550 g Φ c U T) ∧ Nat.card (w206550 g Φ c U T) ≤ G^[3] g := by
  classical
  let S := (w977728 (Option (U ⊕ T)) g).filter fun H => H ≠ 0 ∧ v992012 g H
  let F : Finset K := S.biUnion fun H => (w621787 (w970900 c U ξ T) H).roots.toFinset
  have hmem : ∀ β : w206550 g Φ c U T, β.1.1 ∈ F := by
    intro β
    obtain ⟨H, w152520, w954584, w528251⟩ := β.2.1
    refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨w030427 w954584, w152520, w954584⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (w639008 hΦ.2.2.2.2.1 w152520), Polynomial.IsRoot,
      w817282]
    exact w528251
  let f : w206550 g Φ c U T → F × Fin Φ.n := fun β => (⟨β.1.1, hmem β⟩, β.1.2)
  have hf : Function.Injective f := by
    intro β β' h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hcard : Nat.card (w206550 g Φ c U T) ≤ F.card * Φ.n := by
    refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin]
  have hF : F.card ≤ S.card * g := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun H hH => ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (w190060 _ (Finset.mem_filter.1 hH).2.2))
  have hσ : Fintype.card (Option (U ⊕ T)) ≤ g + 1 := by
    rw [Fintype.card_option]
    have := w388451 hΦ
    omega
  have hS : S.card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) :=
    (Finset.card_filter_le _ _).trans (w591306.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hσ)))
  calc Nat.card (w206550 g Φ c U T) ≤ F.card * Φ.n := hcard
    _ ≤ S.card * g * g := Nat.mul_le_mul hF (w804391 hΦ)
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ G^[3] g := v708517 hG g

theorem w319448 (hΦ : Φ.w534570 g c U T) (j : γ) :
    w854558 g (w970900 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, w152520, w954584, w528251⟩ := hΦ.2.2.2.2.2.1 j
  refine ⟨rename (Option.map Sum.inl) H, fun h => w152520 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h, map_zero])), (w951798 (Option U) (Option (U ⊕ T)) g g H 0).2.2.2.2.2.2.2.2.2.1 w954584 _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (w970900 c U ξ T)) ∘ Option.map Sum.inl) =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, w528251, map_zero]

theorem w731864 (hΦ : Φ.w534570 g c U T) (l : Fin (r + 1)) :
    w854558 g (w970900 c U ξ T) (ξ l) :=
  (hΦ.2.2.2.2.2.2 l).1

theorem w460405 (hL : v074912.v602443 G) (hG : w767388 G) (hΦ : Φ.w534570 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    w854558 (G^[2] g) (w970900 c U ξ T) (ξ l / ξ b) ∧
      w854558 (G^[2] g) (w970900 c U ξ T) (w185648 ξ b β l) := by
  obtain ⟨-, w890316, -⟩ := hL
  let E : w198150 := { K := K, τ := U ⊕ T, y := w970900 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hw : ∀ l, w854558 (G g) E.y (ξ l) := fun l => w968506 (hG.w016201 1 g) (hΦ.2.2.2.2.2.2 l).1
  have h2 : 2 ≤ G g := by have := hG.w188650 g; omega
  obtain ⟨w094685, w423175⟩ := w245607 hb β l h2
  exact ⟨(w890316 E (G g) (Fin (r + 1))).1 ξ _ hw w094685, (w890316 E (G g) (Fin (r + 1))).1 ξ _ hw w423175⟩

theorem w601945 (hL : v074912.v602443 G) (hG : w767388 G) (hΦ : Φ.w534570 g c U T) {m : ℕ} (hm : g ≤ m)
    {u : K} (hu : w854558 m (w970900 c U ξ T) u) (i : Fin Φ.n) :
    w854558 (G^[3] m) (w970900 c U ξ T) u⁻¹ ∧ w854558 (G^[3] m) (w970900 c U ξ T) (Φ.D i u / u) := by
  haveI := w778057 (k := k) (K := K)
  obtain ⟨w571516, -, -, -, -, -, -, w188932, -⟩ := hL
  let E : w198150 := { K := K, τ := U ⊕ T, y := w970900 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hcard : Fintype.card E.τ ≤ m := (w388451 hΦ).trans hm
  have hinv : w854558 (G m) E.y u⁻¹ := (w571516 E m u u hu hu).2.2.2.1
  have hD : w854558 (G m) E.y (Φ.D i u) :=
    w188932 E m ((Φ.D i).restrictScalars ℚ) u ⟨hcard, hcard, w410273 hΦ i hm⟩ hu
  have hq : w854558 (G (G m)) E.y (Φ.D i u / u) := by
    rw [div_eq_mul_inv]
    exact (w571516 E (G m) _ _ hD hinv).2.1
  exact ⟨w968506 (hG.w324033 (i := 1) (j := 3) (by norm_num) le_rfl) hinv,
    w968506 (hG.w324033 (i := 2) (j := 3) (by norm_num) le_rfl) hq⟩

theorem w156171 (hL : v074912.v602443 G) (hG : w767388 G) (hΦ : Φ.w534570 g c U T) {m : ℕ} (hm : g ≤ m)
    (y : Fin Φ.n → K) (hy : ∀ i, w854558 m (w970900 c U ξ T) (y i)) :
    w854558 (G^[5] m) (w970900 c U ξ T) (w432388 Φ y) := by
  have w023342 : ∀ a t, w854558 (G^[3] m) (w970900 c U ξ T) (Φ.D t (y a) / y a) := fun a t =>
    (w601945 hL hG hΦ hm (hy a) t).2
  obtain ⟨-, w890316, -⟩ := hL
  let E : w198150 := { K := K, τ := U ⊕ T, y := w970900 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hn : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin]
    exact ((w804391 hΦ).trans hm).trans (hG.w016201 3 m)
  have h := (w890316 E (G^[3] m) (Fin Φ.n)).2 (Matrix.of fun a t => Φ.D t (y a) / y a) hn fun a t => w023342 a t
  rw [← Function.iterate_succ_apply' G 3 m] at h
  exact w968506 (hG.w324033 (by norm_num) le_rfl) h

end w387988.w430892.w515944
