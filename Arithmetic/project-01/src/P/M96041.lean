import P.M20782

noncomputable section

open MvPolynomial

namespace w675311.w971503

variable {s N d c : ℕ}

abbrev U (s N d : ℕ) : Type := MvPolynomial (w141595 s N d) ℤ

def v657442 {A : Type} [CommRing A] (F : w572068 s N A) : U s N d →+* A :=
  eval₂Hom (Int.castRingHom A) fun α => F.coeff α.1

def w585939 (s N d : ℕ) : w572068 s N (U s N d) := w770926 (d := d) (X : w141595 s N d → U s N d)

abbrev J (s N c d : ℕ) : Type := v167553 s N d ⊕ ((Fin c → v167553 s N d) × (Fin c → Fin N))

def w354531 {A : Type} [CommRing A] (c d : ℕ) (F : w572068 s N A) : J s N c d → v288669 N A :=
  Sum.elim (w553143 d F) fun p : (Fin c → v167553 s N d) × (Fin c → Fin N) => v015178 (w553143 d F) p.1 p.2

theorem w387212 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : w141595 s N d → A) :
    map f (w770926 x) = w770926 (f ∘ x) := by
  simp only [w770926, map_sum, map_monomial, Function.comp]

theorem w278956 {A : Type} [CommRing A] (F : w572068 s N A) (α : w141595 s N d) : v657442 F (X α) = F.coeff α.1 := by
  simp [v657442]

theorem w666946 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : w572068 s N A) :
    v657442 (d := d) (map f F) = f.comp (v657442 F) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [v657442, coeff_map]

theorem w224386 (k : w566127) {A : Type} [CommRing A] (F : w572068 s N A) (hF : w294144 d F) :
    map (v657442 F) (w585939 s N d) = F := by
  rw [w585939, w387212]
  have : (v657442 (d := d) F) ∘ (X : w141595 s N d → U s N d) = fun α => F.coeff α.1 := funext fun α => w278956 F α
  rw [this]
  exact ((k.w547636 s N A F).2.2.2.1 d hF).2.2.2

theorem w493725 (k : w566127) : w294144 d (w585939 s N d) :=
  ((k.w547636 s N (U s N d) 0).2.2.2.2.1 d (X : w141595 s N d → U s N d)).1

theorem w590659 (k : w566127) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : w572068 s N A)
    (β : v167553 s N d) : w553143 d (map f F) β = map f (w553143 d F β) := by
  obtain ⟨e, -, he⟩ := (k.w553143 s N d).1
  ext α
  rw [he, coeff_map, coeff_map, he]

theorem w759248 (k : w566127) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : w572068 s N A) :
    w910061 f (w354531 c d F) = w354531 c d (map f F) := by
  have ht : w553143 d (map f F) = w910061 f (w553143 d F) := funext fun β => w590659 k f F β
  funext j
  rcases j with β | p
  · exact (w590659 k f F β).symm
  · show map f (v015178 (w553143 d F) p.1 p.2) = v015178 (w553143 d (map f F)) p.1 p.2
    rw [ht, ((k.gen N A (v167553 s N d) (w553143 d F)).2.2.2 B f).2.1 c p.1 p.2]

theorem w586118 (k : w566127) {A : Type} [CommRing A] (F : w572068 s N A) (hF : w294144 d F) :
    w354531 c d F = w910061 (v657442 F) (w354531 c d (w585939 s N d)) := by
  rw [w759248 k, w224386 k F hF]

theorem w225804 (k : w566127) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : w572068 s N A) (x : Fin N → K) :
    w662836 (gen (w354531 c d F)) φ x ↔ w662836 (gen (w553143 d F)) φ x ∧ ∀ (ι : Fin c → v167553 s N d) (κ : Fin c → Fin N), eval₂ φ x (v015178 (w553143 d F) ι κ) = 0 := by
  rw [((k.gen N A (J s N c d) (w354531 c d F)).1 K φ x).1, ((k.gen N A (v167553 s N d) (w553143 d F)).1 K φ x).1]
  simp only [w354531, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

theorem w249754 (k : w566127) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : w572068 s N A) (hF : w294144 d F)
    (x : Fin N → K) : w662836 (gen (w354531 c d (w585939 s N d))) (φ.comp (v657442 F)) x ↔ w662836 (gen (w354531 c d F)) φ x := by
  rw [((k.gen N (U s N d) (J s N c d) (w354531 c d (w585939 s N d))).1 K (φ.comp (v657442 F)) x).1,
    ((k.gen N A (J s N c d) (w354531 c d F)).1 K φ x).1, w586118 k F hF]
  simp only [w910061, eval₂_map]

theorem w813513 (k : w566127) {A : Type} [CommRing A] (F : w572068 s N A) (hF : w294144 d F)
    (I : Fin N × Fin N → v973332 s N →₀ ℕ) : v657442 F (w141780 I (w585939 s N d)).det = (w141780 I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    ← ((k.w547636 s N (U s N d) (w585939 s N d)).2.2.2.2.2.1 A (v657442 F)).2.2.1 I, w224386 k F hF]

theorem w067622 {A : Type} [CommRing A] (F : w572068 s N A) (w : U s N d) :
    w080660 F (rename Subtype.val w) = v657442 F w := by
  simp only [w080660, v657442, coe_eval₂Hom, eval₂_rename]
  rfl

def w753068 (s N c d : ℕ) : Set (U s N d) :=
  {u | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : v288669 N (U s N d)) * X l ^ e ∈ gen (w354531 c d (w585939 s N d))}

theorem w107066 {u : U s N d} : u ∈ w753068 s N c d ↔
    u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : v288669 N (U s N d)) * X l ^ e ∈ gen (w354531 c d (w585939 s N d)) := Iff.rfl

def w508236 (s N d : ℕ) : Set (U s N d) := {u | ∃ I, (w141780 I (w585939 s N d)).det = u}

theorem w850494 {u : U s N d} : u ∈ w508236 s N d ↔ ∃ I, (w141780 I (w585939 s N d)).det = u := Iff.rfl

theorem w073473 (S : Set (U s N d)) : ∃ T : Finset (U s N d), ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set _) := by
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (U s N d) S))
  exact ⟨T, hT, h⟩

theorem v918387 {A K : Type} [CommRing A] [Field K] (ρ : A →+* K) {S : Set A} {T : Finset A}
    (h : Ideal.span S = Ideal.span (T : Set A)) {u : A} (hu : u ∈ S) (hρ : ρ u ≠ 0) : ∃ t ∈ T, ρ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have hle : Ideal.span (T : Set A) ≤ RingHom.ker ρ := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 (hc t ht)
  have hu' : u ∈ Ideal.span (T : Set A) := by rw [← h]; exact Ideal.subset_span hu
  exact hρ (RingHom.mem_ker.1 (hle hu'))

abbrev w206550 (w255866 w229600 : Finset (U s N d)) : Type := {x // x ∈ w255866} × {x // x ∈ w229600}

def v505362 (s N : ℕ) (f : w572068 s N ℂ → (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (F : w572068 s N ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ 1) → ‖f F x‖ ≤ C * R ^ D

theorem v505362.mono {C C' R : ℝ} {D D' : ℕ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hC' : C ≤ C') (hD : D ≤ D') :
    C * R ^ D ≤ C' * R ^ D' :=
  mul_le_mul hC' (pow_le_pow_right₀ hR hD) (pow_nonneg (zero_le_one.trans hR) _) (hC.trans hC')

theorem v505362.add {f g : w572068 s N ℂ → (Fin N → ℂ) → ℂ} (hf : v505362 s N f) (hg : v505362 s N g) :
    v505362 s N fun F x => f F x + g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C + C', D + D', add_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  calc ‖f F x + g F x‖ ≤ ‖f F x‖ + ‖g F x‖ := norm_add_le _ _
    _ ≤ C * R ^ D + C' * R ^ D' := add_le_add (h F R x hR hF hx) (h' F R x hR hF hx)
    _ ≤ C * R ^ (D + D') + C' * R ^ (D + D') :=
      add_le_add (v505362.mono hR hC le_rfl (Nat.le_add_right _ _)) (v505362.mono hR hC' le_rfl (Nat.le_add_left _ _))
    _ = (C + C') * R ^ (D + D') := by ring

theorem v505362.mul {f g : w572068 s N ℂ → (Fin N → ℂ) → ℂ} (hf : v505362 s N f) (hg : v505362 s N g) :
    v505362 s N fun F x => f F x * g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h F R x hR hF hx) (h' F R x hR hF hx) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _))

theorem v505362.const (a : ℂ) : v505362 s N fun _ _ => a := ⟨‖a‖, 0, norm_nonneg _, fun F R x _ _ _ => by simp⟩

theorem v505362.coeff (α : v973332 s N →₀ ℕ) : v505362 s N fun F _ => F.coeff α :=
  ⟨1, 1, zero_le_one, fun F R x _ hF _ => by simpa using hF α⟩

theorem v505362.v910903 (i : Fin N) : v505362 s N fun _ x => x i := ⟨1, 0, zero_le_one, fun F R x _ _ hx => by simpa using hx i⟩

theorem v505362.spec (w : U s N d) : v505362 s N fun F _ => v657442 F w := by
  induction w using MvPolynomial.induction_on
  next a => simpa [v657442] using v505362.const (s := s) (N := N) (a : ℂ)
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p α hp => simpa only [map_mul, w278956] using hp.mul (v505362.coeff α.1)

theorem v505362.ev (q : v288669 N (U s N d)) : v505362 s N fun F x => eval x (map (w971503.v657442 F) q) := by
  induction q using MvPolynomial.induction_on
  next a => simpa only [map_C, eval_C] using v505362.spec a
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p i hp => simpa only [map_mul, map_X, eval_X] using hp.mul (v505362.v910903 i)

theorem v505362.w405995 {ι : Type} [Fintype ι] (f : ι → w572068 s N ℂ → (Fin N → ℂ) → ℂ) (h : ∀ i, v505362 s N (f i)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i F R x, 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → (∀ j, ‖x j‖ ≤ 1) →
      ‖f i F x‖ ≤ C * R ^ D := by
  choose C D hC h using h
  refine ⟨∑ i, C i, ∑ i, D i, Finset.sum_nonneg fun i _ => hC i, fun i F R x hR hF hx =>
    (h i F R x hR hF hx).trans (v505362.mono hR (hC i) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)))⟩

end w675311.w971503

namespace w675311

open w971503

theorem w300859 : w566127 → w629461 := by
  intro k s N c d
  obtain ⟨w255866, w553500, w000901⟩ := w073473 (w753068 s N c d)
  obtain ⟨w229600, w789912, w974919⟩ := w073473 (w508236 s N d)
  have good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : w572068 s N L), w294144 d F →
      (w966096 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ p : w206550 w255866 w229600, O.valuation (v657442 F (p.1.1 * p.2.1)) = 1) := by
    intro L _ O F hF
    constructor
    · rintro ⟨F₀, rfl, hR, I, hI⟩
      have h₀ : w294144 d F₀ := by
        have := hF
        rwa [w294144, support_map_of_injective F₀ (f := O.subtype) fun a b h => Subtype.ext h] at this
      refine ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, ?_⟩
      have hd : ∀ j, (w354531 c d (w585939 s N d) j).IsHomogeneous
          (Sum.elim (fun _ => d) (fun _ => c * (d - 1)) j : ℕ) := by
        rintro (β | ⟨ι, κ⟩)
        · exact ((k.w553143 s N d).2 (U s N d) (w585939 s N d) (w493725 k)).1 β
        · exact (k.gen N (U s N d) (v167553 s N d) (w553143 d (w585939 s N d))).2.2.1 d c
            ((k.w553143 s N d).2 (U s N d) (w585939 s N d) (w493725 k)).1 ι κ
      obtain ⟨u, m, hu, hm⟩ := k.w721993 N (U s N d) (J s N c d) (IsLocalRing.ResidueField O)
        (w354531 c d (w585939 s N d)) (Sum.elim (fun _ => d) (fun _ => c * (d - 1)))
        ((IsLocalRing.residue O).comp (v657442 F₀)) hd (by
          intro K _ ψ x hx
          have hx' := (w225804 k _ F₀ x).1 ((w249754 k (ψ.comp (IsLocalRing.residue O)) F₀ h₀ x).1 hx)
          obtain ⟨ι, κ, w713276⟩ := hR K _ x hx'.1
          exact w713276 (hx'.2 ι κ))
      obtain ⟨ta, w630299, w151823⟩ := v918387 ((IsLocalRing.residue O).comp (v657442 F₀)) w000901
        (w107066.2 ⟨by rintro rfl; exact hu (map_zero _), m, hm⟩) hu
      obtain ⟨tb, w802162, htb'⟩ := v918387 ((IsLocalRing.residue O).comp (v657442 F₀)) w974919 (w850494.2 ⟨I, rfl⟩) (by
        rw [RingHom.comp_apply, w813513 k F₀ h₀, IsLocalRing.residue_ne_zero_iff_isUnit]
        exact hI)
      refine ⟨(⟨ta, w630299⟩, ⟨tb, w802162⟩), ?_⟩
      show O.valuation (v657442 (map O.subtype F₀) (ta * tb)) = 1
      rw [w666946, RingHom.comp_apply]
      refine (O.valuation_eq_one_iff (v657442 F₀ (ta * tb))).1 ?_
      rw [map_mul]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 w151823).mul
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 htb')
    · rintro ⟨hO, ⟨⟨ta, w630299⟩, ⟨tb, w802162⟩⟩, w573381⟩
      have hv' : O.valuation (v657442 F (ta * tb)) = 1 := w573381
      obtain ⟨-, m, hm⟩ := w107066.1 (w553500 w630299)
      obtain ⟨I, rfl⟩ := w850494.1 (w789912 w802162)
      obtain ⟨F₀, hF₀, h₀⟩ : ∃ F₀ : w572068 s N O, map O.subtype F₀ = F ∧ w294144 d F₀ :=
        ⟨w770926 (d := d) fun α => ⟨F.coeff α.1, hO α.1⟩, by
          rw [w387212]
          exact ((k.w547636 s N L F).2.2.2.1 d hF).2.2.2, ((k.w547636 s N O 0).2.2.2.2.1 d _).1⟩
      subst hF₀
      rw [w666946, RingHom.comp_apply] at hv'
      have hu := (O.valuation_eq_one_iff (v657442 F₀ (ta * (w141780 I (w585939 s N d)).det))).2 hv'
      rw [map_mul] at hu
      unfold w966096 v589840
      refine ⟨F₀, rfl, fun K _ φ x hx => ?_, I, ?_⟩
      · by_contra hc
        push Not at hc
        have w408410 := (w249754 k φ F₀ h₀ x).2 ((w225804 k φ F₀ x).2 ⟨hx, hc⟩)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
        have h1 := w408410.2 _ (hm i)
        simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
        exact mul_ne_zero ((isUnit_of_mul_isUnit_left hu).map φ).ne_zero (pow_ne_zero m hi) h1
      · rw [← w813513 k F₀ h₀]
        exact isUnit_of_mul_isUnit_right hu
  have arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (p : w206550 w255866 w229600) (F : w572068 s N ℂ) (R : ℝ), w294144 d F → 1 ≤ R →
      (∀ α, ‖F.coeff α‖ ≤ R) → ∀ x ∈ v439092 (w553143 d F), ‖x‖ = 1 → ∃ (ι : Fin c → v167553 s N d) (κ : Fin c → Fin N),
        ‖v657442 F (p.1.1 * p.2.1)‖ ≤ B * R ^ e * ‖eval x (v015178 (w553143 d F) ι κ)‖ := by
    have w873088 : ∀ p : w206550 w255866 w229600, p.1.1 ≠ 0 ∧ ∃ m, ∀ l : Fin N,
        (C p.1.1 : v288669 N (U s N d)) * X l ^ m ∈ gen (w354531 c d (w585939 s N d)) := fun p => w107066.1 (w553500 p.1.2)
    choose w713276 m hm using w873088
    choose q hq using fun (p : w206550 w255866 w229600) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm p i)
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := v505362.w405995 (ι := w206550 w255866 w229600 × Fin N × J s N c d)
      (fun t F x => eval x (map (v657442 F) (q t.1 t.2.1 t.2.2))) fun t => v505362.ev (q t.1 t.2.1 t.2.2)
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := v505362.w405995 (ι := w206550 w255866 w229600) (fun p F _ => v657442 F p.2.1) fun p => v505362.spec p.2.1
    have hK : 0 ≤ (Fintype.card (J s N c d) : ℝ) * C₁ * C₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) hC₂
    refine ⟨Fintype.card (J s N c d) * C₁ * C₂ + 1, D₁ + D₂, by linarith, fun p F R hF hR hc x hx hx1 => ?_⟩
    have w221876 : 0 ≤ R := zero_le_one.trans hR
    have hx' : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx1.le
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := by
      by_contra h
      push Not at h
      exact absurd hx1 (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 h))
    have key : v657442 F p.1.1 * x i ^ m p = ∑ j, eval x (map (v657442 F) (q p i j)) * eval x (w354531 c d F j) := by
      have := congrArg (fun w => eval x (map (v657442 F) w)) (hq p i)
      simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X] at this
      rw [← this, w586118 k F hF]
      rfl
    rcases isEmpty_or_nonempty ((Fin c → v167553 s N d) × (Fin c → Fin N)) with hE | hE
    · exfalso
      have : IsEmpty (J s N c d) :=
        ⟨fun j => j.elim (fun β => hE.false (fun _ => β, fun _ => i)) hE.false⟩
      have h0 := hq p i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      rw [C_mul_X_pow_eq_monomial] at h0
      exact w713276 p (monomial_eq_zero.1 h0.symm)
    · obtain ⟨π, hπ⟩ := Finite.exists_max
        fun π : (Fin c → v167553 s N d) × (Fin c → Fin N) => ‖eval x (v015178 (w553143 d F) π.1 π.2)‖
      refine ⟨π.1, π.2, ?_⟩
      have hG : ∀ j, ‖eval x (w354531 c d F j)‖ ≤ ‖eval x (v015178 (w553143 d F) π.1 π.2)‖ := by
        rintro (β | π')
        · have h0 : eval x (w354531 c d F (Sum.inl β)) = 0 := hx.2 β
          rw [h0, norm_zero]
          exact norm_nonneg _
        · exact hπ π'
      have ha : ‖v657442 F p.1.1‖ ≤ Fintype.card (J s N c d) * C₁ * R ^ D₁ *
          ‖eval x (v015178 (w553143 d F) π.1 π.2)‖ := by
        calc ‖v657442 F p.1.1‖ ≤ ‖v657442 F p.1.1‖ * ‖x i‖ ^ m p := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
          _ = ‖∑ j, eval x (map (v657442 F) (q p i j)) * eval x (w354531 c d F j)‖ := by rw [← key, norm_mul, norm_pow]
          _ ≤ ∑ j, ‖eval x (map (v657442 F) (q p i j))‖ * ‖eval x (w354531 c d F j)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
          _ ≤ ∑ _j : J s N c d, C₁ * R ^ D₁ * ‖eval x (v015178 (w553143 d F) π.1 π.2)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul (h₁ (p, i, j) F R x hR hc hx') (hG j) (norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg w221876 _))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hb := h₂ p F R x hR hc hx'
      rw [map_mul, norm_mul]
      calc ‖v657442 F p.1.1‖ * ‖v657442 F p.2.1‖ ≤ (Fintype.card (J s N c d) * C₁ * R ^ D₁ *
            ‖eval x (v015178 (w553143 d F) π.1 π.2)‖) * (C₂ * R ^ D₂) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁)
              (pow_nonneg w221876 _)) (norm_nonneg _))
        _ = Fintype.card (J s N c d) * C₁ * C₂ * R ^ (D₁ + D₂) * ‖eval x (v015178 (w553143 d F) π.1 π.2)‖ := by ring
        _ ≤ (Fintype.card (J s N c d) * C₁ * C₂ + 1) * R ^ (D₁ + D₂) * ‖eval x (v015178 (w553143 d F) π.1 π.2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w221876 _))
              (norm_nonneg _)
  refine ⟨⟨Fintype.card (w206550 w255866 w229600),
    fun l => rename Subtype.val (((Fintype.equivFin _).symm l).1.1 * ((Fintype.equivFin _).symm l).2.1),
    fun L _ O F hF => ?_, ?_⟩⟩
  · rw [good L O F hF]
    simp only [w067622]
    refine and_congr Iff.rfl ⟨fun ⟨p, hp⟩ => ⟨Fintype.equivFin _ p, by simpa using hp⟩, fun ⟨l, hl⟩ => ⟨_, hl⟩⟩
  · obtain ⟨B, e, hB, h⟩ := arch
    exact ⟨B, e, hB, fun l F R hF hR hc x hx hx1 => by
      simpa only [w067622] using h ((Fintype.equivFin _).symm l) F R hF hR hc x hx hx1⟩

end w675311
