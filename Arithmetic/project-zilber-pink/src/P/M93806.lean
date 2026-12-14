module
public import P.M62933
public import P.M53397
public import P.M82799

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

namespace w466598

variable (P : w466598 g M)

abbrev v687809 : Type := MvPolynomial P.v185394 ℤ ⧸ P.v714870

theorem v583550 (G : MvPolynomial P.v185394 ℤ) : G ∈ P.v714870 ↔ aeval P.w763552 G = 0 :=
  RingHom.mem_ker

private theorem w295069 (G : MvPolynomial P.v185394 ℤ) {S : Set (w951984 g)}
    (hS : Set.range P.w763552 ⊆ S) : aeval P.w763552 G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem w715765 {F : w034115 g} (hF : F ∈ w666587 g M) {S : Set (w951984 g)}
    (hS : Set.range P.w763552 ⊆ S) : algebraMap (w034115 g) (w951984 g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.w298428 hF
  have h := P.w295069 G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : w951984 g) * algebraMap (w034115 g) (w951984 g) F) =
      algebraMap (w034115 g) (w951984 g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (w951984 g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem w449152 (f : Frame g M) (i : w594081 g) {F : w034115 g}
    (hF : F ∈ w666587 g M) {S : Set (w951984 g)} (hS : Set.range P.w763552 ⊆ S) :
    ((Matrix.of fun a j : w594081 g => w200425 a (P.w763552 (Sum.inl (f j)))).updateCol i
      fun a => w200425 a (algebraMap (w034115 g) (w951984 g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : w594081 g => w200425 a (P.w763552 (Sum.inl (f j)))).updateCol i
      (fun a => w200425 a (algebraMap (w034115 g) (w951984 g) F)) =
      Matrix.of fun a j => w200425 a (algebraMap (w034115 g) (w951984 g)
        (Function.update (fun s => w252331 M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, w763552]
  rw [heq, w772568]
  exact P.w715765 (w233715 hF f i) hS

private theorem w229193 {c : ℕ} (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    {f : Frame g M} (hf : W f ∉ P.v714870) : Function.Injective f := by
  intro i j hij
  by_contra w713276
  apply hf
  rw [v583550, hW]
  have h := w772568 (fun s => w252331 M (f s))
  rw [Matrix.det_zero_of_column_eq w713276 (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : w951984 g) * algebraMap (w034115 g) (w951984 g) (w637918 fun s => w252331 M (f s)) = 0
  rw [← h, mul_zero]

private theorem w007505 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem w013881 {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem w465219 (hfin : w399623 g M) (w592256 : w555918 g M)
    (w062432 : w688208 g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (w380926 : ∀ f, (W f).IsWeightedHomogeneous P.v668546 (w277345 g))
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    (D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ)
    (w706330 : ∀ E, (D E).IsWeightedHomogeneous P.v668546 (g + 2))
    (hD : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.v185394 ℤ)
    (w967557 : ∀ k, (ch k).IsWeightedHomogeneous P.v668546 (4 ^ g))
    (hch : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → w908040 σ) ∧
        aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n)) :
    ∃ (a : ℤ) (m : ℕ) (w667821 : Fin m → Fin r × Frame g M × (Fin g → w935068 g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((w667821 α).2.1 i) : P.v185394))ᶜ : Finset P.v185394) →
        MvPolynomial P.v185394 ℤ)
      (Δ : Fin m → MvPolynomial P.v185394 ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.v714870) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.v668546 e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((w667821 α).2.1 i) : P.v185394))ᶜ : Finset P.v185394) =>
          pderiv (j : P.v185394) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.v714870, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (w667821 α).2.1 ∉ P.v714870 ∧ D (w667821 α).2.2 ∉ P.v714870 ∧
        C a * (ch (w667821 α).1 * D (w667821 α).2.2 * W (w667821 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.v714870 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : w594081 g => algebraMap P.v687809
          (Localization.Away (Ideal.Quotient.mk P.v714870 (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f i)))) :
        MvPolynomial (w594081 g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.v714870 (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → w935068 g M) // t x ∉ P.v714870}
  have w696261 : ∀ l : Φ, W l.1.2.1 ∉ P.v714870 := fun l h => l.2 (P.v714870.mul_mem_left _ h)
  have w577480 : ∀ l : Φ, D l.1.2.2 ∉ P.v714870 := fun l h =>
    l.2 (P.v714870.mul_mem_right (W l.1.2.1) (P.v714870.mul_mem_left (ch l.1.1) h))
  let fr : Φ → w594081 g ↪ P.v185394 := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.w229193 W hW (w696261 l))⟩
  have w107972 : ∀ l : Φ, aeval P.w763552 (t l.1) ≠ 0 := fun l h => l.2 ((P.v583550 _).2 h)
  let t' : Φ → w951984 g := fun l => (aeval P.w763552 (t l.1))⁻¹
  have ht' : ∀ l, aeval P.w763552 (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (w107972 l)
  let S : Φ → Set (w951984 g) := fun l => insert (t' l) (Set.range P.w763552)
  have hsub : ∀ l, Set.range P.w763552 ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → w951984 g := fun l =>
    (c : w951984 g) * aeval P.w763552 (ch l.1.1) * aeval P.w763552 (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.w295069 _ (hsub l)))
      (P.w295069 _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have w841431 : ∀ l : Φ, (Matrix.of fun a j => w200425 a (P.w763552 (fr l j))) =
      Matrix.of fun a j : w594081 g => w200425 a (P.w763552 (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have w557112 : ∀ l, w l * (Matrix.of fun a j => w200425 a (P.w763552 (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : w594081 g => w200425 a (P.w763552 (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => w200425 a
          (algebraMap (w034115 g) (w951984 g) ((fun s => w252331 M (l.1.2.1 s)) j)) := by
      ext a j; simp [w763552]
    rw [w841431, hm, w772568]
    have hf : algebraMap (w034115 g) (w951984 g) (w637918 fun s => w252331 M (l.1.2.1 s)) =
        algebraMap (w034115 g) (w951984 g) (w725268 M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.w763552 (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.w763552 (D l.1.2.2) * aeval P.w763552 (W l.1.2.1) * t' l) *
        aeval P.w763552 (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.w295069 _ (hsub l)) (P.w295069 _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => w200425 a (P.w763552 (fr l j))).updateCol i
      fun a => w200425 a (P.w763552 v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [w841431]
    rcases v with b | y
    · exact P.w449152 l.1.2.1 i (w343485 M b) (hsub l)
    · obtain ⟨nn, hnn, w799918⟩ := hch l.1.1
      obtain ⟨w291879, hint⟩ := P.w299009 (X (Sum.inr y))
      rw [aeval_X] at w291879 hint
      obtain ⟨m, hm⟩ := w805270 hfin w592256 w062432 hnn w291879 hint
      obtain ⟨F, hF, w839783⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (w034115 g) (w951984 g) (w692956 M nn) with w153302
      have hF' : algebraMap (w034115 g) (w951984 g) F = P.w763552 (Sum.inr y) * χ ^ m := by
        rw [← w839783]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply w107972 l
        simp only [t, map_mul, w799918, h0, zero_mul]
      have w010122 : χ ∈ Algebra.adjoin ℚ (S l) := w799918 ▸ P.w295069 _ (hsub l)
      have w011001 : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := w799918 ▸ hinv l
      have w903800 : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => w200425 a (P.w763552 (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => w200425 a (algebraMap (w034115 g) (w951984 g) F)) +
          (-(χ⁻¹ ^ m * ((m : w951984 g) * P.w763552 (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => w200425 a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(w200425 a (P.w763552 (Sum.inr y)))) * w903800
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem w011001 m) (P.w449152 _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem w011001 m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem w010122 _))))
          (P.w449152 _ i (w296677 M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, w572590, hhom, w118582, w477261, hdvd, w306385, het⟩ :=
    w729997.w897872 (K := ℚ) (H := w951984 g) (ι := w594081 g) P.v668546 P.w763552
      P.v714870 P.v583550 (fun G hG m => P.w216790 hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((w967557 l.1.1).mul (w706330 l.1.2.2)).mul (w380926 l.1.2.1)⟩) t' ht'
      (fun _ a => w200425 a) w hw w557112 hs (P.w781881 w592256)
  have w049378 : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.v185394))ᶜ :
      Finset P.v185394) → MvPolynomial P.v185394 ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.v185394))ᶜ :
        Finset P.v185394) => pderiv (j : P.v185394) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.v185394) =>
        pderiv (j : P.v185394) (eqn α i)).det :=
    fun α => w013881 (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose w119388 hrange hdet' using w049378
  refine ⟨a, n, fun α => (frame α).1, w119388, Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : w119388 α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact w572590 α j
  · intro α
    rw [hdet' α]
    exact w118582 α
  · intro α G hG
    rw [hrange α]
    exact w477261 α G hG
  · intro α
    exact ⟨w696261 _, w577480 _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.v714870
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.v714870.mul_mem_left _ hx))
    · exact w306385 ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.v714870
    · have h0 : Ideal.Quotient.mk P.v714870 (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.v714870.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.v714870 (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.v714870 (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact w007505 _
    · exact het ⟨(k, f, E), hx⟩

end w466598

end w439130.w611278
