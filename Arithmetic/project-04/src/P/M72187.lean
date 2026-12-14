import P.M05259
import P.M28784

noncomputable section

open MvPolynomial

namespace w439130.w705092.Cone

private def w483507 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (len : ℕ) (l : Fin len) : R :=
  if h : (l : ℕ) < n then f ⟨l, h⟩ else 0

private def System.w615879 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) : Fin 4 → Fin len → R :=
  ![w483507 (symm (Q.v952775 z) n₁) len, w483507 (symm (Q.den z) n₁) len,
    w483507 (symm (Q.w757149 S z) n₂) len, w483507 (symm (Q.v392561 S z) n₂) len]

private lemma w753487 {L M : Type} [Field L] [Field M] (f : L →+* M)
    (O : ValuationSubring L) : ∃ O' : ValuationSubring M, O'.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, ValuationSubring.ext _ _ fun x => ⟨fun hfx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  rw [ValuationSubring.mem_comap] at hfx
  by_contra hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hunit : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext (by
      simp [inv_mul_cancel₀ ((map_ne_zero f).mpr hx0)])⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map _ _ hunit)
  have : (u : L) = x := by
    have h := congrArg Subtype.val hu
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h
    field_simp at h
    exact h
  exact hx (this ▸ u.2)

private lemma w464150 {L M : Type} [Field L] [Field M] (f : L →+* M) (O : ValuationSubring M)
    (a b : L) : (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (a b : F), b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ a / b ∈ A) := by
    intro F _ A a b hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [key _ _ _ hb, key _ _ _ ((map_ne_zero f).mpr hb), ValuationSubring.mem_comap, map_div₀]

private lemma w838198 {ι κ Γ : Type} [Finite κ] [Nonempty κ] [LinearOrder Γ] (f : ι → Γ) (g : κ → Γ) :
    (∃ j, ∀ i, f i ≤ g j) ↔ ∀ i, ∃ j, f i ≤ g j := by
  refine ⟨fun ⟨j, hj⟩ i => ⟨j, hj i⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max g
  exact ⟨j, fun i => (h i).elim fun j' h' => h'.trans (hj j')⟩

private lemma w252260 (hS : v783835) {M ι κ : Type} [Field M] [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (O : ValuationSubring M) (a : ι → M) (b : κ → M) (c : M) {n len : ℕ}
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (hn : n ≤ len) :
    (∀ l, ∃ l', O.valuation (c ^ n.factorial * w483507 (symm a n) len l) ≤
      O.valuation (w483507 (symm b n) len l')) ↔ ∀ i, ∃ j, O.valuation (c * a i) ≤ O.valuation (b j) := by
  set v := O.valuation
  have hn₀ : 0 < n := Fintype.card_pos.trans_le hι
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨hA₁, hA₂⟩ := (hS M ι a n hι).1 O
  obtain ⟨hB₁, hB₂⟩ := (hS M κ b n hκ).1 O
  have w317558 : ∀ {e : Fin n → M} {k : Fin n}, w483507 e len ⟨k, k.2.trans_le hn⟩ = e k := by
    intro e k
    simp [w483507]
  have w462571 : ∀ s t : ValuationSubring.ValueGroup O, s ^ n.factorial ≤ t ^ n.factorial ↔ s ≤ t :=
    fun s t => pow_le_pow_iff_left₀ zero_le zero_le hfac
  calc (∀ l, ∃ l', v (c ^ n.factorial * w483507 (symm a n) len l) ≤ v (w483507 (symm b n) len l'))
      ↔ ∀ k, ∃ k', v (c ^ n.factorial * symm a n k) ≤ v (symm b n k') := by
        constructor
        · intro H k
          obtain ⟨l', hl'⟩ := H ⟨k, k.2.trans_le hn⟩
          rw [w317558] at hl'
          by_cases hl : (l' : ℕ) < n
          · exact ⟨⟨l', hl⟩, by simpa [w483507, hl] using hl'⟩
          · refine ⟨⟨0, hn₀⟩, hl'.trans ?_⟩
            simp [w483507, hl]
        · intro H l
          by_cases hl : (l : ℕ) < n
          · obtain ⟨k', hk'⟩ := H ⟨l, hl⟩
            exact ⟨⟨k', k'.2.trans_le hn⟩, by simpa [w483507, hl] using hk'⟩
          · exact ⟨⟨0, hn₀.trans_le hn⟩, by simp [w483507, hl]⟩
    _ ↔ ∀ i, ∃ j, v (c * a i) ≤ v (b j) := by
        constructor
        · intro H i
          obtain ⟨k, hk⟩ := hA₁ i
          obtain ⟨k', hk'⟩ := H k
          obtain ⟨j, hj⟩ := hB₂ k'
          refine ⟨j, (w462571 _ _).mp ?_⟩
          calc v (c * a i) ^ n.factorial = v c ^ n.factorial * v (a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v c ^ n.factorial * v (symm a n k) := by gcongr
            _ = v (c ^ n.factorial * symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v (symm b n k') := hk'
            _ ≤ v (b j) ^ n.factorial := hj
        · intro H k
          obtain ⟨i, hi⟩ := hA₂ k
          obtain ⟨j, hj⟩ := H i
          obtain ⟨k', hk'⟩ := hB₁ j
          refine ⟨k', ?_⟩
          calc v (c ^ n.factorial * symm a n k) = v c ^ n.factorial * v (symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v c ^ n.factorial * v (a i) ^ n.factorial := by gcongr
            _ = v (c * a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v (b j) ^ n.factorial := (w462571 _ _).mpr hj
            _ ≤ v (symm b n k') := hk'

private lemma w528141 (hS : v783835) {M ι : Type} [Field M] [Fintype ι] [Nonempty ι]
    (a : ι → M) {n len : ℕ} (hι : Fintype.card ι ≤ n) (hn : n ≤ len) (ha : ∃ i, a i ≠ 0) :
    ∃ l, w483507 (symm a n) len l ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := ((hS M ι a n hι).1 ⊤).1 i
  refine ⟨⟨k, k.2.trans_le hn⟩, fun h0 => hi ?_⟩
  simp only [w483507, k.2, dite_true, Fin.eta] at h0
  rw [h0, map_zero, le_zero_iff, pow_eq_zero_iff (Nat.factorial_ne_zero n)] at hk
  exact (Valuation.zero_iff _).mp hk

private lemma v401393 {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R') (a : ι → R) (n : ℕ)
    (k : Fin n) : f (symm a n k) = symm (f ∘ a) n k := by
  simp only [symm, map_pow, Finset.esymm_map_val, map_sum, map_prod, Function.comp_apply]

private lemma w104209 {R R' σ : Type} [CommRing R] [CommRing R'] (f : R →+* R') (z : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval z P) = aeval (f ∘ z) P :=
  comp_aeval_apply (f := z) f.toIntAlgHom P

private lemma System.v259818 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (z : ι → Fin Q.N → R) (t : ι → Fin Q.N) : f (Q.v952775 z t) = Q.v952775 (fun i => f ∘ z i) t := by
  simp only [System.v952775, System.w465190, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.v454000 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (z : ι → Fin Q.N → R) (t : ι × (ι → Fin Q.N)) :
    f (Q.den z t) = Q.den (fun i => f ∘ z i) t := by
  simp only [System.den, System.w465190, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.w816224 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.v798554 S z i p) = Q.v798554 S (fun i => f ∘ z i) i p := by
  obtain ⟨p₁, p₂⟩ := p
  cases p₁ <;> cases p₂ <;> simp only [System.v798554, Option.elim, map_mul, map_one, w104209] <;> rfl

private lemma System.w959015 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.w757149 S z t) = Q.w757149 S (fun i => f ∘ z i) t := by
  simp only [System.w757149, map_prod, Q.w816224]

private lemma System.w552720 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    f (Q.v392561 S z t) = Q.v392561 S (fun i => f ∘ z i) t := by
  simp only [System.v392561, map_mul, map_prod, Q.w816224, w104209]

private lemma w157673 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : Fin n → R)
    (len : ℕ) (l : Fin len) : f (w483507 g len l) = w483507 (f ∘ g) len l := by
  unfold w483507
  split_ifs <;> simp

private lemma System.w263343 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι]
    [DecidableEq ι] (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) (k : Fin 4) (l : Fin len) :
    f (Q.w615879 S z n₁ n₂ len k l) = Q.w615879 S (fun i => f ∘ z i) n₁ n₂ len k l := by
  have hnum : f ∘ Q.v952775 z = Q.v952775 (fun i => f ∘ z i) := funext (Q.v259818 f z)
  have hden : f ∘ Q.den z = Q.den (fun i => f ∘ z i) := funext (Q.v454000 f z)
  have w373821 : f ∘ Q.w757149 S z = Q.w757149 S (fun i => f ∘ z i) := funext (Q.w959015 f S z)
  have w926297 : f ∘ Q.v392561 S z = Q.v392561 S (fun i => f ∘ z i) := funext (Q.w552720 f S z)
  fin_cases k <;>
    simp only [System.w615879, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, w157673] <;>
    congr 1 <;> funext m <;> simp only [Function.comp_apply, v401393, hnum, hden, w373821, w926297]

private lemma System.w736219 (hL : w398902) (Q : System) {K L : Type} [Field K] [Field L]
    [Algebra K L] (x : Fin Q.N → K) (σ : L ≃ₐ[K] L) :
    ∃ e : Q.w382262 (algebraMap K L ∘ x) ≃ Q.w382262 (algebraMap K L ∘ x), ∀ i, (e i).1 = (i.1.1, σ ∘ i.1.2) := by
  have hmem : ∀ τ : L ≃ₐ[K] L, ∀ i : Q.w382262 (algebraMap K L ∘ x),
      (i.1.1, τ ∘ i.1.2) ∈ Q.w382262 (algebraMap K L ∘ x) := by
    intro τ i
    have h := (hL Q L L (τ : L →+* L) (algebraMap K L ∘ x)).2.1 i.1 i.2
    have hx : (τ : L →+* L) ∘ (algebraMap K L ∘ x) = algebraMap K L ∘ x := funext fun p => τ.commutes (x p)
    rw [hx] at h
    exact h
  refine ⟨⟨fun i => ⟨_, hmem σ i⟩, fun i => ⟨_, hmem σ.symm i⟩, fun i => ?_, fun i => ?_⟩, fun i => rfl⟩ <;>
    exact Subtype.ext (Prod.ext rfl (funext fun p => by simp))

private lemma System.w197925 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (z : ι → Fin Q.N → R)
    (e : ι ≃ ι) (t : ι → Fin Q.N) : Q.v952775 (z ∘ e) t = Q.v952775 z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [System.w465190]

private lemma System.w527086 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (t : ι × (ι → Fin Q.N)) :
    Q.den (z ∘ e) t = Q.den z (e t.1, t.2 ∘ e.symm) :=
  Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by simp [System.w465190]

private lemma System.w561304 (Q : System) {R ι : Type} [CommRing R] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (i : ι)
    (p : Option (Fin Q.N) × Option (Fin Q.q)) : Q.v798554 S (z ∘ e) i p = Q.v798554 S z (e i) p := by
  simp [System.v798554, hS]

private lemma System.w224144 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.w757149 S (z ∘ e) t = Q.w757149 S z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [Q.w561304 S z e hS]

private lemma System.w837679 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    Q.v392561 S (z ∘ e) t = Q.v392561 S z ((e t.1.1, t.1.2), t.2 ∘ e.symm) := by
  unfold System.v392561
  congr 1
  · simp [hS]
  · exact Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by
      simp [Q.w561304 S z e hS]

private lemma System.w994776 (hS : v783835) (hL : w398902) (Q : System) {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGalois K L] (x : Fin Q.N → K) [Fintype (Q.w382262 (algebraMap K L ∘ x))]
    [DecidableEq (Q.w382262 (algebraMap K L ∘ x))] [Nonempty (Q.w382262 (algebraMap K L ∘ x))] [Nonempty (Fin Q.N)]
    [Nonempty (Fin Q.q)] {n₁ n₂ len : ℕ}
    (h₁ : Fintype.card (Q.w382262 (algebraMap K L ∘ x) × (Q.w382262 (algebraMap K L ∘ x) → Fin Q.N)) ≤ n₁)
    (h₁' : Fintype.card (Q.w382262 (algebraMap K L ∘ x) → Fin Q.N) ≤ n₁)
    (h₂ : Fintype.card ((Q.w382262 (algebraMap K L ∘ x) × Fin Q.q) ×
      (Q.w382262 (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂)
    (h₂' : Fintype.card (Q.w382262 (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂)
    (k : Fin 4) (l : Fin len) :
    Q.w615879 (fun i : Q.w382262 (algebraMap K L ∘ x) => i.1.1) (fun i => i.1.2) n₁ n₂ len k l ∈
      (algebraMap K L).range := by
  set S : Q.w382262 (algebraMap K L ∘ x) → Fin Q.r := fun i => i.1.1
  set z : Q.w382262 (algebraMap K L ∘ x) → Fin Q.N → L := fun i => i.1.2
  have key : ∀ σ : L ≃ₐ[K] L, ∃ e : Q.w382262 (algebraMap K L ∘ x) ≃ Q.w382262 (algebraMap K L ∘ x),
      (∀ i, S (e i) = S i) ∧ (fun i => (σ : L →+* L) ∘ z i) = z ∘ e := by
    intro σ
    obtain ⟨e, he⟩ := Q.w736219 hL x σ
    exact ⟨e, fun i => by simp [S, he], funext fun i => by simp [z, he]⟩
  have w855606 : ∀ {n : ℕ} (a : Fin n → L), (∀ m, a m ∈ (algebraMap K L).range) →
      w483507 a len l ∈ (algebraMap K L).range := by
    intro n a ha
    unfold w483507
    split_ifs
    · exact ha _
    · exact zero_mem _
  fin_cases k <;> simp only [System.w615879, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine w855606 _ fun m => ?_
  · refine (hS L _ (Q.v952775 z) n₁ h₁').2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.v259818 (σ : L →+* L) z t
    rw [he, Q.w197925] at h
    exact h
  · refine (hS L _ (Q.den z) n₁ h₁).2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.v454000 (σ : L →+* L) z t
    rw [he, Q.w527086] at h
    exact h
  · refine (hS L _ (Q.w757149 S z) n₂ h₂').2 K (fun σ => ?_) m
    obtain ⟨e, w634621, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.w959015 (σ : L →+* L) S z t
    rw [he, Q.w224144 S z e w634621] at h
    exact h
  · refine (hS L _ (Q.v392561 S z) n₂ h₂).2 K (fun σ => ?_) m
    obtain ⟨e, w634621, he⟩ := key σ
    refine ⟨(e.prodCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.w552720 (σ : L →+* L) S z t
    rw [he, Q.w837679 S z e w634621] at h
    exact h

private lemma System.w406589 (hL : w398902) (Q : System) {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin Q.N → K) (hx : Q.v149832 (algebraMap K L ∘ x)) :
    (Q.w382262 (algebraMap K (AlgebraicClosure K) ∘ x)).encard ≤ (Q.w382262 (algebraMap K L ∘ x)).encard := by
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  have hφ : φ ∘ (algebraMap K (AlgebraicClosure K) ∘ x) = algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x) :=
    funext fun p => by
      change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (algebraMap K _ (x p)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  calc _ ≤ (Q.w382262 (algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x))).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun z => (z.1, φ ∘ z.2)) (fun z hz => ?_) ?_
        · have h := (hL Q _ _ φ (algebraMap K (AlgebraicClosure K) ∘ x)).2.1 z hz
          rw [hφ] at h
          exact h
        · intro z _ z' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (funext fun p => φ.injective (congrFun h.2 p))
    _ = _ := ((hL Q L (AlgebraicClosure L) (algebraMap L _) _).2.2 hx).2.1

theorem w490822 : w397445 := by
  intro w350212 w598609 w502124 w251088 w027095 Q K L _ _ _ _ c x hQ hx hxL hc
  classical
  let w698452 : Fin Q.N → AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ∘ x
  have hxb : Q.w884527 w698452 := (w027095 Q K (AlgebraicClosure K) (algebraMap K _) x).1.2 hx
  obtain ⟨hfin, T, hT⟩ := w502124 Q (AlgebraicClosure K) w698452 hQ hxb
  have : Fintype (Q.w382262 w698452) := hfin.fintype
  have hcard : Fintype.card (Q.w382262 w698452) ≤ c := by
    have h := (Q.w406589 w027095 x hxL).trans hc
    rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  have hbase := (hQ.point _ w698452 hxb).1
  have : Nonempty (Q.w382262 w698452) := ⟨⟨_, hbase⟩⟩
  have : Nonempty (Fin Q.N) := ⟨((hQ.point _ w698452 hxb).2.2.1 _ hbase).choose⟩
  have : Nonempty (Fin Q.q) := ⟨hx.2.choose⟩
  let S : Q.w382262 w698452 → Fin Q.r := fun i => i.1.1
  let n₁ := (Q.N + 1) ^ (c + 1) * (c + 1)
  let n₂ := Fintype.card (Q.w382262 w698452 → Option (Fin Q.N) × Option (Fin Q.q)) +
    Fintype.card ((Q.w382262 w698452 × Fin Q.q) × (Q.w382262 w698452 → Option (Fin Q.N) × Option (Fin Q.q)))
  let len := n₁ + n₂ + Q.N
  have w462571 : Q.N ^ Fintype.card (Q.w382262 w698452) ≤ (Q.N + 1) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h₁' : Fintype.card (Q.w382262 w698452 → Fin Q.N) ≤ n₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact w462571.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : Fintype.card (Q.w382262 w698452 × (Q.w382262 w698452 → Fin Q.N)) ≤ n₁ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul w462571 (by omega)
  have h₂' : Fintype.card (Q.w382262 w698452 → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂ := Nat.le_add_right _ _
  have h₂ : Fintype.card ((Q.w382262 w698452 × Fin Q.q) × (Q.w382262 w698452 → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂ :=
    Nat.le_add_left _ _
  have hn₁ : n₁ ≤ len := by omega
  have hn₂ : n₂ ≤ len := by omega
  have hlen : 0 < len := lt_of_lt_of_le (by positivity) hn₁
  have : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  let A : Fin 4 → Fin len → AlgebraicClosure K := Q.w615879 S (fun i => i.1.2) n₁ n₂ len
  have hA : ∀ k l, A k l ∈ (algebraMap K (AlgebraicClosure K)).range :=
    Q.w994776 w350212 w027095 x h₁ h₁' h₂ h₂'
  let y : AlgebraicClosure K → K := Function.invFun (algebraMap K (AlgebraicClosure K))
  have hy : ∀ k l, algebraMap K _ (y (A k l)) = A k l := fun k l => Function.invFun_eq (hA k l)
  obtain ⟨R₀, R, j, hR₀, hT₀, hTR, hj, hρ⟩ := w251088 K (AlgebraicClosure K)
    (Finset.univ.image x ∪ Finset.univ.image fun kl : Fin 4 × Fin len => y (A kl.1 kl.2)) T
  obtain ⟨xR, w041377, hxR, w484762, hspec⟩ := hT R hTR
  have hx₀ : ∀ p, x p ∈ R₀ := fun p => hT₀ (by simp)
  have hw₀ : ∀ k l, y (A k l) ∈ R₀ := fun k l =>
    hT₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))))
  let x' : Fin Q.N → R₀ := fun p => ⟨x p, hx₀ p⟩
  let u : Fin Q.N → R₀ := fun p => if 0 < Q.wt p then x' p ^ (Q.W / (Q.wt p).toNat) else 0
  have hu : ∀ p, (u p : K) = Q.pow x p := fun p => by
    simp only [u, System.pow]; split_ifs <;> simp [x']
  have w348982 : ∀ {F : Type} [Field F] (f : R₀ →+* F) p, f (u p) = Q.pow (f ∘ x') p := fun f p => by
    simp only [u, System.pow]; split_ifs <;> simp
  let w362677 : Fin 4 → Fin len → R₀ := fun k l => ⟨y (A k l), hw₀ k l⟩
  let w : Fin 5 → Fin len → R₀ := ![w362677 0, w362677 1, w362677 2, w362677 3, w483507 u len]
  have hw0 : w 0 = w362677 0 := rfl
  have hw1 : w 1 = w362677 1 := rfl
  have w503105 : w 2 = w362677 2 := rfl
  have w466624 : w 3 = w362677 3 := rfl
  have w855606 : ∀ {R' : Type} [Zero R'] {n : ℕ} (g : Fin n → R') (h : n ≤ len) (p : Fin n),
      w483507 g len ⟨p, lt_of_lt_of_le p.2 h⟩ = g p := fun g h p => by simp [w483507]
  refine ⟨R₀, x', len, w, hR₀, fun p => rfl, ?_, ?_⟩
  swap
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · show ((w483507 u len l : R₀) : K) = 0 ∨ ∃ p, Q.pow x p = ((w483507 u len l : R₀) : K)
        unfold w483507
        split_ifs with h
        · exact Or.inr ⟨_, (hu _).symm⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨p, by omega⟩, ?_⟩
        show ((w483507 u len ⟨p, _⟩ : R₀) : K) = _
        rw [w855606 u (by omega) p, hu]
  intro L' _ _ ρ₀
  obtain ⟨ρ, w353376⟩ := hρ (AlgebraicClosure L') ((algebraMap L' (AlgebraicClosure L')).comp ρ₀)
  have key : ∀ (r : R₀) (a : R), algebraMap K (AlgebraicClosure K) r = (a : AlgebraicClosure K) →
      algebraMap L' (AlgebraicClosure L') (ρ₀ r) = ρ a := by
    intro r a h
    have : j r = a := Subtype.ext ((hj r).trans h)
    rw [← this, ← RingHom.comp_apply ρ, w353376]
    rfl
  let w966821 : Q.w382262 w698452 → Fin Q.N → AlgebraicClosure L' := fun i => ρ ∘ w041377 i
  obtain ⟨w226156, w195233⟩ := hspec (AlgebraicClosure L') ρ
  have w755455 : ⇑(algebraMap L' (AlgebraicClosure L')) ∘ (⇑ρ₀ ∘ x') = ⇑ρ ∘ xR :=
    funext fun p => key _ _ (hxR p).symm
  have hzb : (fun i : Q.w382262 w698452 => i.1.2) = fun i => R.val ∘ w041377 i :=
    funext fun i => funext fun p => (w484762 i p).symm
  have w777156 : ∀ k l, algebraMap L' (AlgebraicClosure L') (ρ₀ (w362677 k l)) = Q.w615879 S w966821 n₁ n₂ len k l := by
    intro k l
    have h : algebraMap K _ ((w362677 k l : R₀) : K) = ((Q.w615879 S w041377 n₁ n₂ len k l : R) : AlgebraicClosure K) := by
      show algebraMap K _ (y (A k l)) = _
      rw [hy]
      exact (congrArg (fun z => Q.w615879 S z n₁ n₂ len k l) hzb).trans
        (Q.w263343 R.val.toRingHom S w041377 n₁ n₂ len k l).symm
    exact (key _ _ h).trans (Q.w263343 _ _ _ _ _ _ _ _)
  have w167635 : Q.w884527 (ρ₀ ∘ x') := (w027095 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).1.1 (w755455 ▸ w226156)
  obtain ⟨hnum, hden, w926297, w107972⟩ := w598609 Q (AlgebraicClosure L') (Q.w382262 w698452) S w966821 (ρ ∘ xR) hQ w226156 w195233
  have w713276 : ∀ k, (∃ l, Q.w615879 S w966821 n₁ n₂ len k l ≠ 0) → ∃ l, ρ₀ (w362677 k l) ≠ 0 := by
    rintro k ⟨l, hl⟩
    exact ⟨l, fun h => hl (by rw [← w777156, h, map_zero])⟩
  have w373821 : ∃ t, Q.w757149 S w966821 t ≠ 0 := by
    obtain ⟨t, ht⟩ := w926297
    obtain ⟨t', h⟩ := (w107972 ⊤).1 t
    refine ⟨t', fun h0 => ht ?_⟩
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine ⟨w167635, ?_, fun O => ?_⟩
  · intro i
    fin_cases i
    · exact w713276 0 (w528141 w350212 _ h₁' hn₁ hnum)
    · exact w713276 1 (w528141 w350212 _ h₁ hn₁ hden)
    · exact w713276 2 (w528141 w350212 _ h₂' hn₂ w373821)
    · exact w713276 3 (w528141 w350212 _ h₂ hn₂ w926297)
    · obtain ⟨p, hp, hp0⟩ := (hQ.point L' _ w167635).2.2.1 _ (hQ.point L' _ w167635).1
      refine ⟨⟨p, by omega⟩, ?_⟩
      show ρ₀ (w483507 u len ⟨p, _⟩) ≠ 0
      rw [w855606 u (by omega) p, w348982, System.pow, ite_eq_left (hQ.weights.2.2 p hp)]
      exact pow_ne_zero _ hp0
  obtain ⟨O', rfl⟩ := w753487 (algebraMap L' (AlgebraicClosure L')) O
  obtain ⟨hgb, hbelow, w002931⟩ := w107972 O'
  have w573381 := w464150 (algebraMap L' (AlgebraicClosure L')) O'
  refine ⟨fun l => ?_, fun w217862 => ⟨fun a => ?_, ?_⟩⟩
  · have h := (w252260 w350212 O' (Q.v392561 S w966821) (Q.w757149 S w966821) 1 h₂ h₂' hn₂).2
      (fun t => by simpa using hgb t)
    obtain ⟨l', hl'⟩ := h l
    refine ⟨l', (w573381 _ _).2 ?_⟩
    rw [w466624, w503105, w777156 3, w777156 2]
    simp only [one_pow, one_mul] at hl'
    exact hl'
  all_goals
    have hs := ((w027095 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).2.2 w217862).2.2 O'
  · rw [← hs.1 a, w755455, hbelow, System.v538031, pow_mul]
    simp_rw [w573381, hw0, hw1, w777156]
    have h := w252260 w350212 O' (Q.den w966821) (Q.v952775 w966821)
      (algebraMap L' (AlgebraicClosure L') a ^ Q.W) h₁ h₁' hn₁
    simp only [map_mul, map_pow, w777156] at h ⊢
    exact h.symm
  · rw [← hs.2, w755455, w002931, w838198, w838198]
    simp_rw [w573381, w503105, w466624, w777156]
    have h := w252260 w350212 O' (Q.w757149 S w966821) (Q.v392561 S w966821) 1 h₂' h₂ hn₂
    simp only [one_pow, one_mul] at h
    exact h.symm

end w439130.w705092.Cone
