module
public import P.M94473
public import P.M42907

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open NumberField Height Module MvPolynomial w351061 w439130.V w439130.V.w618655

namespace w140776

private theorem v190449 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem v312080 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b :=
  (monotone_nat_of_le_succ (f := fun k => G^[k] b) fun k => by
    show G^[k] b ≤ G^[k + 1] b
    rw [Function.iterate_succ_apply']
    exact v190449 hG _) hij

private theorem w173588 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P 0).1 h hP

private theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 i

private theorem w191211 {σ : Type} {g : ℕ} (a : ℤ) (ha : a.natAbs ≤ 2 ^ g) : v992012 g (C a : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 a ha

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : v992012 g P) :
    v992012 g (rename f P) :=
  (w951798 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w418337 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w586498 h hb, he⟩

private theorem w326829 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, h0, he⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : w854558 g y 0 :=
  ⟨X none, X_ne_zero _, w586498 hg (w721313 none), by simp⟩

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : w854558 g y 1 := by
  have hL := w951798 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : v992012 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (w951798 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem w294349 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (w607049.w809924 θ q) := by
  unfold w607049.w809924
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

variable {C : Type} [Field C] [CharZero C]

private def v080867 {ι : Type} (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private theorem w921950 {ι : Type} (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem w104523 (S : w192698) [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] {N p : ℕ}
    {g : ℕ} (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (lam : Fin p × Fin S.ω.g → S.E)
    (y : Fin N × Fin (S.r + 1) → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (w695476 : S.ω.g ≤ g)
    (hc : ∀ a b l, v686540 g θ (S.ω.c a b l)) (j : Fin N) (hn : 0 < n j ∧ n j ≤ g) (i : Fin p)
    (l : Fin (S.r + 1)) : w913216 (2 * g + 1) (v080867 (v220501 θ lam y)) (coeff S θ lam y hθ n o j i l) := by
  choose q hq hqc using fun a => hc a (o j) l
  let f : Option (Fin (S.r + 1)) → Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) :=
    fun o' => o'.elim none fun l' => some (Sum.inr (j, l'))
  have w143865 : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
  refine ⟨∑ a, X (some (Sum.inl (i, a))) * rename f (q a), MvPolynomial.C (n j : ℤ), ?_, ?_, ?_, ?_⟩
  · refine w586498 ?_ (w418337 Finset.univ _ fun a _ => w248387 (w721313 _) (w903527 f (hq a)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact w191211 _ (by rw [Int.natAbs_natCast]; exact (hn.2.trans (by omega : g ≤ 2 * g + 1)).trans Nat.lt_two_pow_self.le)
  · intro h
    have h' := congrArg Subtype.val h
    rw [w921950] at h'
    simp at h'
    omega
  · apply Subtype.ext
    have w220495 : ∀ a, aeval (fun o' => (v080867 (v220501 θ lam y) (f o') : C)) (q a) =
        aeval (fun m => y (j, m)) (S.ω.c a (o j) l) := by
      intro a
      rw [w294349 θ (q a) _ rfl, hqc a]
      rfl
    rw [MulMemClass.coe_mul, w921950, w921950]
    show _ * w330104 S lam y n o j i l = _
    simp only [w330104, aeval_C, map_sum, map_mul, aeval_X, aeval_rename, Function.comp_def, w220495]
    rw [eq_intCast, Int.cast_natCast, mul_inv_cancel_left₀ w143865]
    rfl

end w140776

open w140776 in
theorem w337041 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) (S : w192698) (g : ℕ) (θ : S.k)
    (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w605702 : ∀ i, w536890 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.w402805 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t)
    (w240261 : ∀ i, w854558 m (fun t : T₀ => v220501 θ lam y t) (v220501 θ lam y i))
    (w107538 : Basis (Fin T₀.card) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (w637352 : w798481.w360299 (w258928 (v220501 θ lam y) w107538) (w037091 T₀)) (j₀ : Fin N) (J₀ : Fin T₀.card → Fin p)
    (h0 : v015178 S θ lam y hθ n o j₀ w107538 J₀ ≠ 0) :
    (∀ J, w913216 (G^[20] m) (w258928 (v220501 θ lam y) w107538).x
      (v015178 S θ lam y hθ n o j₀ w107538 J / v015178 S θ lam y hθ n o j₀ w107538 J₀)) ∧
    ∀ J, w854558 (G^[20] m) ((w258928 (v220501 θ lam y) w107538).x ∘ w037091 T₀) (v015178 S θ lam y hθ n o j₀ w107538 J) := by
  have w982678 := w477733 hL hG (v220501 θ lam y) T₀ w107538 m hcard hind w240261
  obtain ⟨w571516, w890316, -, -, w362630, -, -, w188932, -⟩ := hL
  obtain ⟨_, hD, -⟩ := hS
  let E : w198150 :=
    { K := gen (v220501 θ lam y)
      τ := Fin T₀.card
      y := (w258928 (v220501 θ lam y) w107538).x ∘ w037091 T₀
      indep := w982678.2.1 }
  have w304552 : 2 ≤ m := by omega
  have w723505 : m ≤ G m := v190449 hG m
  have hTm : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have w688451 : G m ≤ G (G m) := v190449 hG _
  have w626430 : G (G m) ≤ G (G (G m)) := v190449 hG _
  have w271595 := w173588 hG m
  have hτ : ∀ b, T₀.card ≤ b → Fintype.card E.τ ≤ b := fun b h => (Fintype.card_fin _).trans_le h
  have hx : ∀ b, w854558 (G m) E.y ((w258928 (v220501 θ lam y) w107538).x b) := w982678.2.2.1
  have w107972 : ∀ i, w854558 (G m) E.y (v080867 (v220501 θ lam y) i) := by
    intro i
    by_cases hi : v220501 θ lam y i = 0
    · have w918091 : v080867 (v220501 θ lam y) i = 0 := Subtype.ext hi
      rw [w918091]
      exact w568469 _ (by omega)
    · have h1 : v080867 (v220501 θ lam y) i = (w258928 (v220501 θ lam y) w107538).x (Fintype.equivFin _ i).succ :=
        Subtype.ext (by simp [v080867, w258928, v812463, w335607, v958394, hi])
      rw [h1]
      exact hx _
  have hcoeff : ∀ i l, w854558 (G (G m)) E.y (coeff S θ lam y hθ n o j₀ i l) := fun i l =>
    (w890316 E (G m) _).1 (v080867 (v220501 θ lam y)) _ w107972
      (w326829 (by omega)
        (w104523 S θ hθ lam y n o hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 j₀ ⟨(hy j₀).1, (hy j₀).2.1⟩ i l))
  have hderiv : ∀ t l, w854558 (G (G m)) E.y (w107538 t (v779970 S θ lam y j₀ l)) := by
    intro t l
    refine w188932 E (G m) (w107538 t) (v779970 S θ lam y j₀ l)
      ⟨hτ _ (hTm.trans w723505), hτ _ (hTm.trans w723505), fun s => ?_⟩ (w107972 (some (Sum.inr (j₀, l))))
    show w854558 (G m) E.y (w107538 t ((w258928 (v220501 θ lam y) w107538).x (w037091 T₀ s)))
    rw [show w107538 t ((w258928 (v220501 θ lam y) w107538).x (w037091 T₀ s)) = if s = t then 1 else 0 from w637352 s t]
    split_ifs
    · exact w354289 _ (by omega)
    · exact w568469 _ (by omega)
  have hentry : ∀ (J : Fin T₀.card → Fin p) i t, w854558 (G (G (G m))) E.y
      (∑ l, coeff S θ lam y hθ n o j₀ (J i) l * w107538 t (v779970 S θ lam y j₀ l)) := by
    intro J i t
    refine (w890316 E (G (G m)) _).1 (Sum.elim (fun w281353 : Fin p × Fin (S.r + 1) => coeff S θ lam y hθ n o j₀ w281353.1 w281353.2)
      (fun w344057 : Fin T₀.card × Fin (S.r + 1) => w107538 w344057.1 (v779970 S θ lam y j₀ w344057.2))) _
      (fun w281353 => ?_) ⟨∑ l, X (Sum.inl (J i, l)) * X (Sum.inr (t, l)), MvPolynomial.C 1, ?_, ?_, ?_, ?_⟩
    · rcases w281353 with w281353 | w344057
      · exact hcoeff _ _
      · exact hderiv _ _
    · refine w586498 ?_ (w418337 Finset.univ _ fun l _ => w248387 (w721313 _) (w721313 _))
      rw [Finset.card_univ, Fintype.card_fin]
      have := hD.2.2.2.1
      omega
    · exact w191211 1 (by simpa using Nat.one_le_two_pow)
    · simp
    · simp [map_sum]
  have w346771 : ∀ J, w854558 (G (G (G (G m)))) E.y (v015178 S θ lam y hθ n o j₀ w107538 J) := fun J =>
    (w890316 E (G (G (G m))) (Fin T₀.card)).2
      (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * w107538 t (v779970 S θ lam y j₀ l))
      (by rw [Fintype.card_fin]; omega) fun i t => hentry J i t
  have w306891 : G m ≤ G^[6] m := v312080 hG m (i := 1) (by norm_num)
  refine ⟨fun J => ?_, fun J => w968506 (v312080 hG m (i := 4) (by norm_num)) (w346771 J)⟩
  have hinv := (w571516 E _ _ _ (w346771 J₀) (w346771 J)).2.2.2.1
  have w502249 := (w571516 E (G (G (G (G (G m))))) _ _ (w968506 (v190449 hG _) (w346771 J)) hinv).2.1
  rw [div_eq_mul_inv]
  refine w326829 (v312080 hG m (i := 7) (by norm_num))
    (w362630 E _ _ (w258928 (v220501 θ lam y) w107538).x _ ⟨hτ _ (hTm.trans (w723505.trans w306891)),
      (Fintype.card_fin _).trans_le (w982678.1.trans w306891), fun b => w968506 w306891 (hx b)⟩ w502249 ?_)
  exact (w258928 (v220501 θ lam y) w107538).w501751.ge IntermediateField.mem_top

end w387988.w430892.w870462
