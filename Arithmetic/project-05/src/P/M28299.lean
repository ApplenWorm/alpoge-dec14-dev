module
public import P.M13364
public import P.M56321
public import P.M96326
public import P.M50205
public import P.M88644
public import P.M25722
public import P.M35996
public import P.M50778

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w615998
open MvPolynomial w439130.V.w618655

private theorem w160305 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P := (w951798 σ σ g g' P P).1 h hP

private theorem w685428 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : v992012 g P) :
    v992012 g (rename f P) := (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w077655 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ) (hP : v992012 g P) :
    v992012 (2 * g) (pderiv i P) := (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem w947694 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (w951798 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((w951798 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem v712164 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) := (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w666174 {σ : Type} (i : σ) : v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

private theorem w057106 {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem w611430 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) :=
  (w951798 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem w528405 {G : ℕ → ℕ} (hG : w767388 G) (m a : ℕ) (ha : a ≤ G (G m)) :
    2 + 2 * (2 * G (G m) + 1 + a) ≤ G^[50] m := by
  obtain ⟨-, -, -, hmono, w005232, w004267, -⟩ := w174552 G hG
  have hβ : G (G m) ≤ G^[3] m := hmono 2 3 m m (by norm_num) le_rfl
  have h7 : 7 ≤ G^[3] m := le_trans (by norm_num) (w004267 m)
  have hmul : 7 * G^[3] m ≤ G^[4] m := (w005232 3 m 7 (G^[3] m) h7 le_rfl).2.1
  have h4 : G^[4] m ≤ G^[50] m := hmono 4 50 m m (by norm_num) le_rfl
  have w754179 := w004267 m
  have h5 : 2 + 2 * (2 * G (G m) + 1 + a) ≤ 7 * G^[3] m := by omega
  exact h5.trans (hmul.trans h4)

private theorem w360072 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : σ → A)
    (h : MvPolynomial σ ℤ) : aeval (fun i => f (z i)) h = f (aeval z h) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w014352 {σ κ Ω : Type} [CommRing κ] [CommRing Ω] [Algebra κ Ω] (W : σ → Ω)
    (h : MvPolynomial σ ℤ) : aeval W (MvPolynomial.map (Int.castRingHom κ) h) = aeval W h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, map_X, aeval_X, aeval_X]

private theorem w723645 {γ k A σ : Type} [Field k] [CommRing A] [Algebra k A] (c : γ → k) (z : σ → A)
    (Q : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => algebraMap k A (c j)) z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem w624783 {γ k σ : Type} [Field k] [DecidableEq σ] (c : γ → k) (Q : MvPolynomial (γ ⊕ σ) ℤ)
    (j : σ) : pderiv j (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr j) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp, Derivation.leibniz, pderiv_X]
    | inr i =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.w126505 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem w713358 {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {x : Fin (r + 1) → K}
    (hx : ∀ l, x l ∈ O) (p : MvPolynomial (Fin (r + 1)) k) : aeval x p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

private theorem w951931 {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {a : k} (ha : a ≠ 0) :
    O.valuation (algebraMap k K a) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hk a)
  have h2 := (O.valuation_le_one_iff _).mpr (hk a⁻¹)
  refine le_antisymm h1 ?_
  have : O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : _) = O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) := this.symm
    _ ≤ O.valuation (algebraMap k K a) := mul_le_of_le_one_right' h2

private theorem w706604 {G : ℕ → ℕ} (hT : v483322 G) (hΦ : Φ.w534570 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (i : Fin Φ.n) (l : Fin (r + 1)) : w854558 (G (g + 2)) (w970900 c U ξ T) (Φ.D i (ξ l / ξ b)) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  let v : Fin (r + 1) ⊕ Fin (r + 1) → K := Sum.elim ξ fun j => Φ.D i (ξ j)
  have w573381 : ∀ j, w854558 (g + 2) (w970900 c U ξ T) (v j) := by
    rintro (j | j)
    · exact w968506 (by omega) (hΦ.2.2.2.2.2.2 j).1
    · exact w968506 (by omega) ((hΦ.2.2.2.2.2.2 j).2 i)
  have hnum : v992012 (g + 2) (MvPolynomial.X (Sum.inr l) * MvPolynomial.X (Sum.inl b) -
      MvPolynomial.X (Sum.inl l) * MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) :=
    w160305 (by omega) (w947694 (v712164 (w666174 _) (w666174 _)) (v712164 (w666174 _) (w666174 _)))
  have hden : v992012 (g + 2) (MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inl b) :
      MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) := w160305 (by omega) (v712164 (w666174 _) (w666174 _))
  have hq : w913216 (g + 2) v (Φ.D i (ξ l / ξ b)) := by
    refine ⟨_, _, hnum, hden, ?_, ?_⟩
    · simpa [v] using mul_ne_zero hb hb
    · have h := Derivation.leibniz_div (Φ.D i) (ξ l) (ξ b)
      simp only [v, map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [h]
      simp only [smul_eq_mul]
      field_simp
  exact (hT.1.2.1 (w228390 hΦ) (g + 2) _).1 v _ w573381 hq

theorem w898610 (G G' G'' : ℕ → ℕ) (w513829 : v383889 1 G G') (hJ' : v383889 1 G' G'') (hT : v483322 G) (hC : w564646 G)
    (hL : w301977 G G') {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.w126505 o ξ) {U : Finset γ} {T : Finset (Fin (r + 1))}
    (hΦ : Φ.w534570 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (O : ValuationSubring K) (hk : ∀ a, algebraMap k K a ∈ O) (hx : ∀ l, ξ l / ξ b ∈ O)
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) (w242877 : Fintype.card ι' ≤ g)
    (w925897 : ∀ i, w854558 (G' g) (w970900 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i)))
    (hτ : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (X : Fin (r + 1) → L) (N : ℕ)
      (R : Fin N → MvPolynomial (Fin (r + 1)) k),
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p = 0 → aeval X p = 0) ∧
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval (fun l => ξ l / ξ b) p) < 1) ∧
      (∀ i, aeval X (τ i) = 0) ∧
      (∀ l, w854558 (G'^[9] g) (w970900 c U ξ T) (aeval (fun j => ξ j / ξ b) (R l)) ∧ aeval X (R l) = 0) ∧
      (∀ V : Fin (r + 1) → L, (∀ l, ∑ j, aeval X (pderiv j (R l)) * V j = 0) →
        ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → ∑ j, aeval X (pderiv j p) * V j = 0) ∧
      ∀ F : MvPolynomial (Fin N × Fin Φ.n) ℤ, v992012 2 F →
        O.valuation (aeval (fun q => Φ.D q.2 (aeval (fun j => ξ j / ξ b) (R q.1))) F) < 1 →
        aeval (fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)) F = 0 := by
  classical
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b with w099048
  have w779249 : w767388 G := w513829.1
  let w : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → K :=
    Sum.elim (fun j => algebraMap k K (c j))
      (Sum.elim x (Sum.elim (fun q => Φ.D q.1 (x q.2)) fun j => aeval x (τ j)))
  have w322930 : ∀ i, w i ∈ O := by
    rintro (j | l | q | j)
    · exact hk _
    · exact hx l
    · show Φ.D q.1 (x q.2) ∈ O
      rw [show Φ.D q.1 (x q.2) = aeval x (d q.1 q.2) from hd q.1 q.2]
      exact w713358 hk hx _
    · exact w713358 hk hx (τ j)
  let w090870 : _ → O := fun i => ⟨w i, w322930 i⟩
  let w698452 := fun i => IsLocalRing.residue O (w090870 i)
  have hres : ∀ h : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ, aeval w698452 h = 0 ↔ O.valuation (aeval w h) < 1 := by
    intro h
    rw [show aeval w698452 h = IsLocalRing.residue O (aeval w090870 h) from w360072 _ _ h,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    rw [show ((aeval w090870 h : O) : K) = aeval w h from (w360072 O.subtype w090870 h).symm]
  haveI : CharZero (IsLocalRing.ResidueField O) := by
    let f : k →+* IsLocalRing.ResidueField O :=
      (IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hk)
    letI := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  have w799595 : g + 2 ≤ G' g := (Nat.le_self_pow (by omega) (g + 2)).trans (hJ'.1.2 g)
  have w135223 : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ G' g := by
    have hn : Φ.n ≤ ω.g := by simpa using Φ.independent.fintype_card_le_finrank
    have h1 := hΦ.2.1
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := hJ'.1.2 g
    have h4 : Φ.n * (r + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have w048693 : G g ≤ G' g := le_trans (w779249.1 ((w174552 G w779249).1 g).le) (w582231 w513829 g)
  have w688451 : G (g + 2) ≤ G' g :=
    (w779249.1 ((Nat.le_self_pow (by omega) (g + 2)).trans (w779249.2 g))).trans (w582231 w513829 g)
  have w711671 : ∀ i, w854558 (G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))))
      (w970900 c U ξ T) (w i) := by
    have hg1 : G' g ≤ G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) :=
      Nat.le_add_right _ _
    rintro (j | l | q | j)
    · exact w968506 (by omega) (w319448 hΦ j)
    · exact w968506 (w048693.trans hg1) (w064642 hT hΦ hb l)
    · exact w968506 (w688451.trans hg1) (w706604 hT hΦ hb q.1 q.2)
    · exact w968506 hg1 (w925897 j)
  set g' := G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) with hg'
  obtain ⟨m, Ω, _, _, _, W, w442759, hgm, w763151, hWx, w703352, hWs, w132038⟩ := hL g' _ _ w698452 (by omega)
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (IsLocalRing.ResidueField O) Ω).injective
  have w940551 : ∀ h : MvPolynomial _ ℤ, aeval W h = 0 → aeval w698452 h = 0 := fun h hh => by
    have := hWx (MvPolynomial.map (Int.castRingHom (IsLocalRing.ResidueField O)) h) (by rwa [w014352])
    rwa [w014352] at this
  have w515689 : ∀ h : MvPolynomial _ ℤ, v992012 (G^[50] m) h → aeval w698452 h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun w713276 => w132038 h hb w713276 h0
  have w055771 : ∀ h : MvPolynomial _ ℤ, v992012 (G^[50] m) h → O.valuation (aeval w h) < 1 → aeval W h = 0 :=
    fun h hb w573381 => w515689 h hb ((hres h).2 w573381)
  have w293587 : w440010 w W := by
    have w723505 : G g' ≤ G^[50] m := by
      have := (w174552 G w779249).2.2.2.1 1 50 g' m (by norm_num) hgm
      simpa using this
    refine hC (w228390 hΦ) g' _ w ⟨?_, by omega, ?_⟩ Ω W fun h hh hw0 =>
      w055771 h (w461152.w586498 w723505 hh)
        (by have w492100 : aeval w h = 0 := hw0; rw [w492100, map_zero]; exact zero_lt_one)
    · show Fintype.card (U ⊕ T) ≤ g'
      have h1 := hΦ.2.1
      have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h3 : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega
    · exact w711671
  have hc₁ : w440010 c fun j => W (Sum.inl j) := fun h hh => by
    have h1 : aeval w (rename Sum.inl h) = 0 := by
      rw [aeval_rename]
      exact (w360072 (algebraMap k K) c h).trans (by rw [hh, map_zero])
    have := w293587 _ h1
    rwa [aeval_rename] at this
  have hc₂ : w440010 (fun j => W (Sum.inl j)) c := fun h hh => by
    have h1 : aeval W (rename Sum.inl h) = 0 := by rw [aeval_rename]; exact hh
    have h2 := (hres _).1 (w940551 _ h1)
    rw [aeval_rename, show w ∘ Sum.inl = fun j => algebraMap k K (c j) from rfl,
      w360072 (algebraMap k K) c h] at h2
    by_contra w713276
    rw [w951931 hk w713276] at h2
    exact lt_irrefl _ h2
  obtain ⟨ψ, hψ⟩ := w452475 hΦ.1 hc₁ hc₂
  letI : Algebra k Ω := ψ.toAlgebra
  have w293929 : ∀ a, algebraMap k Ω a = ψ a := fun _ => rfl
  set X : Fin (r + 1) → Ω := fun l => W (Sum.inr (Sum.inl l)) with w836095
  let w175011 : γ ⊕ Fin (r + 1) → γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) :=
    Sum.elim Sum.inl fun l => Sum.inr (Sum.inl l)
  have w383080 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval w (rename w175011 Q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) Q := fun Q => by
    rw [aeval_rename]
    exact congrArg (fun f => aeval f Q) (funext fun v => by cases v <;> rfl)
  have w483342 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval W (rename w175011 Q) = aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) Q := fun Q => by
    rw [aeval_rename]
    refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
    cases v with
    | inl j => exact (hψ j).symm
    | inr l => rfl
  have w798851 : ∀ p : MvPolynomial (Fin (r + 1)) k, ∃ (e : MvPolynomial γ ℤ) (Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ),
      aeval c e ≠ 0 ∧ algebraMap k K (aeval c e) * aeval x p = aeval w (rename w175011 Q) ∧
        algebraMap k Ω (aeval c e) * aeval X p = aeval W (rename w175011 Q) := by
    intro p
    obtain ⟨e, Q, he, hQ⟩ := w374898 hΦ.1 p
    refine ⟨e, Q, he, ?_, ?_⟩
    · have := congrArg (aeval x) hQ
      rwa [map_mul, aeval_C, w723645, ← w383080] at this
    · have := congrArg (aeval X) hQ
      rwa [map_mul, aeval_C, w723645, ← w483342] at this
  have w961616 : ∀ e : MvPolynomial γ ℤ, aeval W (rename Sum.inl e) = algebraMap k Ω (aeval c e) := fun e => by
    rw [aeval_rename, w293929, ← w360072 ψ c e]
    exact congrArg (fun f => aeval f e) (funext fun j => (hψ j).symm)
  have w718888 : ∀ e : MvPolynomial γ ℤ, aeval w (rename Sum.inl e) = algebraMap k K (aeval c e) := fun e => by
    rw [aeval_rename]
    exact w360072 (algebraMap k K) c e
  have w036682 : ∀ (p : MvPolynomial (Fin (r + 1)) k) i, w i = aeval x p → W i = aeval X p := by
    intro p i hi
    obtain ⟨e, Q, he, hxQ, w056727⟩ := w798851 p
    have h0 : aeval w (rename Sum.inl e * MvPolynomial.X i - rename w175011 Q) = 0 := by
      rw [map_sub, map_mul, w718888, aeval_X, hi, hxQ, sub_self]
    have h1 := w293587 _ h0
    rw [map_sub, map_mul, w961616, aeval_X, ← w056727, sub_eq_zero] at h1
    exact mul_left_cancel₀ ((map_ne_zero _).mpr he) h1
  have ha : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval x p = 0 → aeval X p = 0 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, w056727⟩ := w798851 p
    rw [hp, mul_zero] at hxQ
    have := w293587 _ hxQ.symm
    rw [← w056727] at this
    exact (mul_eq_zero.mp this).resolve_left ((map_ne_zero _).mpr he)
  have w367314 : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval x p) < 1 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, w056727⟩ := w798851 p
    rw [hp, mul_zero] at w056727
    have := (hres _).1 (w940551 _ w056727.symm)
    rwa [← hxQ, map_mul, w951931 hk he, one_mul] at this
  have w886642 : ∀ j, aeval X (τ j) = 0 := by
    intro j
    rw [← w036682 (τ j) (Sum.inr (Sum.inr (Sum.inr j))) rfl]
    have w400513 : 1 ≤ G^[50] m := by
      obtain ⟨-, -, -, hmono, -, w004267, -⟩ := w174552 G w779249
      have := hmono 3 50 m m (by norm_num) le_rfl
      have := w004267 m
      omega
    have := w055771 (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr j))))
      (w160305 w400513 (w666174 _)) (by simpa [w] using hτ j)
    simpa using this
  have w311473 : ∀ i l, W (Sum.inr (Sum.inr (Sum.inl (i, l)))) = aeval X (d i l) :=
    fun i l => w036682 (d i l) _ (hd i l)
  have hcU : AlgebraicIndependent ℚ fun j : U => c j := by
    have h := hΦ.2.2.2.2.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap k K).toRatAlgHom h
  set Z : U → Ω := fun j => W (Sum.inl (j : γ)) with w508491
  have w541697 : AlgebraicIndependent ℚ Z := by
    have h := hcU.map' (f := ψ.toRatAlgHom) ψ.injective
    convert h using 1
    funext j
    exact (hψ j).symm
  have hZc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k Ω (c j)) := by
    intro j
    obtain ⟨H, w152520, w954584, hH⟩ := hΦ.2.2.2.2.2.1 j
    have h1 : w854558 g Z (algebraMap k Ω (c j)) := by
      refine ⟨H, w152520, w954584, ?_⟩
      have w990265 : (fun o : Option U => o.elim (algebraMap k Ω (c j)) Z) =
          fun o => ψ (o.elim (c j) fun j' : U => c j') := funext fun v => by
        cases v with
        | none => rfl
        | some j' => exact (hψ j').symm
      rw [w990265, w360072, hH, map_zero]
    exact IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
      (w301977.w592472 w541697 h1)
  obtain ⟨B, hB, hBmax⟩ : ∃ B : Finset (Fin (r + 1)), AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1))) ∧
      ∀ l : Fin (r + 1), l ∉ B → ¬ AlgebraicIndependent ℚ fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))) := by
    classical
    let S := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter
      fun B : Finset (Fin (r + 1)) => AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1)))
    have h0 : (∅ : Finset (Fin (r + 1))) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinj : Function.Injective
          (Sum.elim id fun t : (∅ : Finset (Fin (r + 1))) => absurd t.2 (Finset.notMem_empty _) : U ⊕ _ → U) := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · exact congrArg _ h
        · exact absurd hb (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
      convert w541697.comp _ hinj using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · exact absurd ht (Finset.notMem_empty _)
    obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card ⟨_, h0⟩
    refine ⟨B, (Finset.mem_filter.mp hBS).2, fun l hl hind => ?_⟩
    have w627888 : insert l B ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let φ : U ⊕ (insert l B : Finset (Fin (r + 1))) → Option (U ⊕ B) := Sum.elim (fun j => some (Sum.inl j))
        fun t => if h : (t : Fin (r + 1)) = l then none
          else some (Sum.inr ⟨t, (Finset.mem_insert.mp t.2).resolve_left h⟩)
      have hφ : Function.Injective φ := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · simpa [φ] using h
        · by_cases hb' : b = l <;> simp [φ, hb'] at h
        · by_cases ha' : a = l <;> simp [φ, ha'] at h
        · by_cases ha' : a = l <;> by_cases hb' : b = l
          · subst ha'; subst hb'; rfl
          · simp [φ, ha', hb'] at h
          · simp [φ, ha', hb'] at h
          · simp only [φ, Sum.elim_inr, ha', hb', dite_false, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
            subst h
            rfl
      convert hind.comp φ hφ using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · by_cases h : t = l
        · subst h
          simp [φ]
        · simp [φ, h]
    have := hBmax _ w627888
    rw [Finset.card_insert_of_notMem hl] at this
    omega
  haveI : IsScalarTower ℚ (IsLocalRing.ResidueField O) Ω := IsScalarTower.of_algebraMap_eq fun q => by simp
  have w966374 : AlgebraicIndependent ℚ fun t : w442759 => W t := w703352.1.restrictScalars (algebraMap ℚ _).injective
  let E₁ : w198150 := { K := Ω, τ := w442759, y := fun t : w442759 => W t, indep := w966374 }
  have w331605 : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ m := by omega
  have hrel : ∀ l, ∃ P : MvPolynomial (Option (U ⊕ B)) ℤ, v992012 (G (G m)) P ∧
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) P = 0 ∧ (l ∉ B →
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) (pderiv none P) ≠ 0) := by
    intro l
    by_cases hl : l ∈ B
    · exact ⟨0, (w951798 (Option (U ⊕ B)) (Option (U ⊕ B)) (G (G m)) 0 0 0).2.1, map_zero _, fun h => absurd hl h⟩
    · have w346044 : Fintype.card E₁.τ ≤ m := by
        show Fintype.card w442759 ≤ m
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ w442759).trans w331605
      have w580306 : Fintype.card (Option (U ⊕ B)) ≤ m := by
        have h1 := hΦ.2.1
        have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
        have h3 : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
        omega
      have w578199 := hT.1.2.2.1 E₁ m (Option (U ⊕ B)) (fun o => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))))
        ⟨w346044, w580306, fun o => by
          rcases o with _ | (j | t)
          · exact hWs _
          · exact hWs _
          · exact hWs _⟩ (hBmax l hl)
      let E₂ : w198150 := { K := Ω, τ := U ⊕ B, y := Sum.elim Z fun t : B => X (t : Fin (r + 1)), indep := hB }
      obtain ⟨P, hPb, hP0, hP1⟩ := hT.1.2.2.2.2.2.2.1 E₂ (G m) (X l) w578199
      exact ⟨P, hPb, hP0, fun _ => hP1⟩
  choose R' w574968 w513716 w313588 using hrel
  let f : Fin (r + 1) → Option (U ⊕ B) → γ ⊕ Fin (r + 1) := fun l o =>
    o.elim (Sum.inr l) (Sum.elim (fun j => Sum.inl (j : γ)) fun t => Sum.inr (t : Fin (r + 1)))
  let w290550 : Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := fun l => rename (f l) (R' l)
  let R : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun l => aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (w290550 l)
  have w663348 : ∀ l (Q : MvPolynomial (Option (U ⊕ B)) ℤ),
      aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) (rename (f l) Q) =
        aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) Q := by
    intro l Q
    rw [aeval_rename]
    refine congrArg (fun F => aeval F Q) (funext fun o => ?_)
    rcases o with _ | (j | t)
    · rfl
    · exact hψ j
    · rfl
  have w365658 : ∀ l, aeval X (R l) = 0 := fun l => by
    rw [w723645, w663348]
    exact w513716 l
  have w675626 : ∀ l, aeval x (R l) = aeval w (rename w175011 (w290550 l)) := fun l => by
    rw [w723645, w383080]
  have hpd : ∀ l j, pderiv j (R l) = aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (pderiv (Sum.inr j) (w290550 l)) :=
    fun l j => w624783 c (w290550 l) j
  have hf_inj : ∀ l, l ∉ B → Function.Injective (f l) := by
    intro l hl
    rintro (_ | (u₁ | ⟨u₁, hu₁⟩)) (_ | (w188269 | ⟨w188269, hu₂⟩)) h
    · rfl
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₂) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inl, Sum.inl.injEq] at h
      rw [Subtype.ext h]
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₁) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      obtain rfl := h
      rfl
  have w528665 : ∀ l, l ∉ B → ∀ j, j ∉ insert l B → pderiv j (R l) = 0 := by
    intro l hl j hj
    rw [hpd, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro w573381
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (R' l) w573381)
    rcases o with _ | (j' | ⟨t, ht⟩)
    · simp only [f, Option.elim_none, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_self _ _)
    · simp [f] at ho
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_of_mem ht)
  have hR₁ : ∀ l, l ∉ B → aeval X (pderiv l (R l)) ≠ 0 := by
    intro l hl
    rw [hpd, w723645, show (Sum.inr l : γ ⊕ Fin (r + 1)) = f l none from rfl,
      pderiv_rename (hf_inj l hl), w663348]
    exact w313588 l hl
  have w958863 : g' ≤ G (G m) := by
    have h1 := (w174552 G w779249).1 m
    have h2 := (w174552 G w779249).1 (G m)
    omega
  have w626430 : G (G (G m)) ≤ G'^[9] g := by
    obtain ⟨-, -, -, hmono, -, -, -⟩ := w174552 G w779249
    obtain ⟨-, -, -, w464507, w754823, -, -⟩ := w174552 G' hJ'.1
    have h1 : G (G (G m)) ≤ G' g' := le_trans (hmono 3 50 m m (by norm_num) le_rfl) w763151
    have h2 : g' ≤ G'^[2] g := by
      rw [hg']
      exact (w754823 1 g (G' g) _ le_rfl w135223).1
    have h3 : G' g' ≤ G'^[3] g := hJ'.1.1 h2
    have h4 : G'^[3] g ≤ G'^[9] g := w464507 3 9 g g (by norm_num) le_rfl
    omega
  have w858999 : ∀ l, w854558 (G'^[9] g) (w970900 c U ξ T) (aeval x (R l)) := by
    intro l
    have hRb : v992012 (G (G m)) (rename w175011 (w290550 l)) := w685428 w175011 (w685428 (f l) (w574968 l))
    have h1 : v992012 (G (G m)) (1 : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ) := by
      simpa using (w951798 (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) Unit (G (G m)) 0 0 0).2.2.2.1 1
        (Nat.one_le_two_pow)
    have hq := ((hT.1.2.1 (w228390 hΦ) (G (G m)) _).1 w (aeval x (R l))
      (fun i => w968506 w958863 (w711671 i)) ⟨rename w175011 (w290550 l), 1, hRb, h1, by simp, by rw [map_one]; exact (one_mul (aeval x (R l))).trans (w675626 l)⟩)
    exact w968506 w626430 hq
  refine ⟨Ω, inferInstance, inferInstance, X, r + 1, R, ha, w367314, w886642, fun l => ⟨w858999 l, w365658 l⟩, ?_, ?_⟩
  · intro V hV p hp
    exact w357285 hΦ.1 Z hZc hB R w528665 (fun l _ => w365658 l) hR₁ V (fun l _ => hV l) p hp
  · intro F hF w573381
    let s : Fin (r + 1) × Fin Φ.n → MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ :=
      fun q => ∑ j, rename w175011 (pderiv (Sum.inr j) (w290550 q.1)) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))
    have w221939 : ∀ q : Fin (r + 1) × Fin Φ.n, aeval w (s q) = Φ.D q.2 (aeval x (R q.1)) := by
      intro q
      have hD := w671996.v259204 ((Φ.D q.2).restrictScalars ℤ)
        (Sum.elim (fun j => algebraMap k K (c j)) x) (w290550 q.1)
      rw [Fintype.sum_sum_type] at hD
      simp only [Sum.elim_inl, Sum.elim_inr, Derivation.coe_restrictScalars, Derivation.map_algebraMap, smul_zero,
        Finset.sum_const_zero, zero_add, smul_eq_mul] at hD
      rw [show aeval x (R q.1) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) (w290550 q.1) from
        w723645 c x (w290550 q.1)]
      refine Eq.trans ?_ hD.symm
      simp only [s, map_sum, map_mul, aeval_X, w383080, mul_zero, Finset.sum_const_zero, zero_add]
      rfl
    have w217322 : ∀ q : Fin (r + 1) × Fin Φ.n,
        aeval W (s q) = ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j) := by
      intro q
      simp only [s, map_sum, map_mul, aeval_X, w483342, hpd, w723645]
      exact Finset.sum_congr rfl fun j _ => by rw [w311473]
    have w172889 : v992012 (G^[50] m) (aeval s F) := by
      have hβ : ∀ q : Fin (r + 1) × Fin Φ.n, v992012 (2 * G (G m) + 1 + (r + 1)) (s q) := fun q => by
        have h := w057106 Finset.univ (fun j : Fin (r + 1) => rename w175011 (pderiv (Sum.inr j) (w290550 q.1)) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))) fun j _ =>
          v712164 (w685428 w175011 (w077655 _ (w685428 (f q.1) (w574968 q.1)))) (w666174 _)
        simpa using h
      refine w160305 ?_ (w611430 hF s hβ)
      have hr : r + 1 ≤ G (G m) := by
        have h1 := hΦ.2.1
        have h2 := (w174552 G w779249).1 m
        have h3 := (w174552 G w779249).1 (G m)
        omega
      exact w528405 w779249 m (r + 1) hr
    have hcomp : ∀ (A : Type) [CommRing A] (z : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → A),
        aeval z (aeval s F) = aeval (fun q => aeval z (s q)) F := fun A _ z => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have h1 : O.valuation (aeval w (aeval s F)) < 1 := by
      rw [hcomp, show (fun q => aeval w (s q)) = fun q => Φ.D q.2 (aeval x (R q.1)) from funext w221939]
      exact w573381
    have h2 := w055771 (aeval s F) w172889 h1
    rwa [hcomp, show (fun q => aeval W (s q)) = fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)
      from funext w217322] at h2


end w615998
end w387988.w430892
