import P.M31156

noncomputable section
namespace w403962.w897473
open Polynomial w357961.w560388.w846893

theorem w509001 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem w965745 {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (w814969 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : w814969 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [w509001, ← hq hu, hw]

theorem w023940 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : w603371 a N G) : (w324745 G).IsWeightedHomogeneous (w814969 a)
      (a * N) := by
  rw [w324745, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (w965745 a _ (hG.w607557 i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (w814969 a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem w160218 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (w324745 G) = w324745 (G.map (MvPolynomial.map f)) := by
  rw [w324745, w324745, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem w649443 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename w223656 (w324745 G) = w263850 G := by
  change (MvPolynomial.rename w223656).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : w223656 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [w223656]

section w665400
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w718348 :
    (WittVector.map (w236479 K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* w292256 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* v129527 K w501759) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, w236479]

private theorem w557090 {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem w767277 (j : Fin 3) :
    WittVector.map (w236479 K).toRingHom (w579048 p K j) = w317477 p w501759 K
      (w223656 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [w579048, w317477, w236479, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [w579048, w317477, w236479, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [w579048, w317477]

theorem w571661 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    w236479 K (w922048 p K G i) = (w072503 p K G m0 0).coeff i := by
  have hu : WittVector.map (w236479 K).toRingHom ∘ w579048 p K =
      w317477 p w501759 K ∘ w223656 :=
    funext w767277
  have h : w236479 K (w922048 p K G i) = (WittVector.map (w236479 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w579048 p K)
        (w324745 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, w718348, hu, w072503,
    ← MvPolynomial.eval₂_rename, w649443]
  rfl

theorem w134656 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (w072503 p K G m0 1).coeff 0 = MvPolynomial.C (w186276 m0) -
      (MvPolynomial.X (w076321 3 0) * MvPolynomial.X (w076321 0 0) + MvPolynomial.X
        (w076321 4 0) * MvPolynomial.X (w076321 2 0)) := by
  have hc : ∀ x : WittVector p (v129527 K w501759), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : w611698 G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [w072503, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem w088649 (ζ : Fin 5 → WittVector p K) (P : w292256 K) :
    ev K w501759 ζ (w236479 K P) = MvPolynomial.eval (w489540 ζ) P := by
  rw [ev, w236479, MvPolynomial.aeval_rename]
  rfl

theorem w476158 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (w611698 G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (w489540 ζ) (w922048 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (w489540 ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* w292256 K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (w489540 ζ) (w922048 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (w489540 ζ)) (w579048 p K j))
      (w324745 G)).coeff i := by
    rw [w922048, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ w223656) (w324745 G) = 0 := by
    rw [← MvPolynomial.eval_rename, w649443]
    exact hζ
  have w694113 := w557090 2 (w324745 G)
    (fun j => WittVector.map (MvPolynomial.eval (w489540 ζ)) (w579048 p K j))
    (ζ ∘ w223656) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [w579048, w489540]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, w694113, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end w665400

private theorem w372184 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    w303618 a (w223656 v.1) * w269440 p (w076321 (w223656 v.1) v.2) =
      (w804696 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [w303618, w814969, w804696, w223656, w076321, w269440] <;>
    field_simp

private theorem w391887 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (w223656 v.1) * w269440 p (w076321 (w223656 v.1) v.2) ≤
      (w804696 a p v : ℝ) / p := by
  rw [← w372184 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold w269440; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [w303618, w223656, ha']

theorem w125977 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (w223656 v.1) * w357961.w560388.w846893.w269440 p (w076321
        (w223656 v.1) v.2) ≤ (w804696 a p v : ℝ) / p)
    {e : ℕ} {P : w292256 K} (hP : P.IsWeightedHomogeneous (w804696 a p) e) :
    w236479 K P ∈ w271546 p w501759 K ω ((e : ℝ) / p) := by
  rw [w271546, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, v957260, w509001, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem w827940 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : w292256 K} (hP : P.IsWeightedHomogeneous (w804696 a p) e) :
    w236479 K P ∈ w271546 p w501759 K (w303618 a) ((e : ℝ) / p) ∧
      w236479 K P ∈ w271546 p w501759 K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨w125977 _ (fun v => (w372184 a p hp v).le) hP,
    w125977 _ (w391887 a p hp ha) hP⟩

theorem w514689 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    w199037 p w501759 K (MvPolynomial.X 0) = w236479 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [w199037, MvPolynomial.aeval_X, w236479, MvPolynomial.rename_X]
  simp [w317477]
  rfl

end w403962.w897473

