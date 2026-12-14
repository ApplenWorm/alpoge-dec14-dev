import P.M47438

noncomputable section
namespace w439130.D
open Polynomial w357961.w560388.w846893

theorem w509001 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem w000253 {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (w850106 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : w850106 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [w509001, ← hq hu, hw]

theorem w925265 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) : (w925569 G).IsWeightedHomogeneous (w850106 a) (a * N) := by
  rw [w925569, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (w000253 a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (w850106 a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • w850106 a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem w790397 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (w925569 G) = w925569 (G.map (MvPolynomial.map f)) := by
  simp only [w925569]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem w121254 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename w642895 (w925569 G) = w118198 G := by
  simp only [w925569, w118198]
  change (MvPolynomial.rename w642895).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : w642895 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [w642895]

section w665400
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w607803 (j : Fin 3) :
    WittVector.map (w647319 K).toRingHom (w991243 p K j) = w317477 p w184290 K (w642895 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [w991243, w317477, w647319, w074208]; exact MvPolynomial.rename_X _ _
  | 1 => simp [w991243, w317477, w647319, w074208]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [w991243, w317477]

theorem w141649 :
    (WittVector.map (w647319 K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* w101995 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* v129527 K w184290) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, w647319]

theorem w725592 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    w647319 K (w289551 p K G i) = (w439441 p K G m0 0).coeff i := by
  have h : w647319 K (w289551 p K G i) = (WittVector.map (w647319 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (w647319 K).toRingHom ∘ w991243 p K = w317477 p w184290 K ∘ w642895 :=
    funext fun j => w607803 j
  rw [h, MvPolynomial.eval₂_comp_left, w141649, hu, w439441, ← MvPolynomial.eval₂_rename,
    w121254]
  rfl

theorem w845140 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (w439441 p K G m0 1).coeff 0 = MvPolynomial.C (w933866 m0) -
      (MvPolynomial.X (w074208 3 0) * MvPolynomial.X (w074208 0 0) + MvPolynomial.X (w074208 4 0) * MvPolynomial.X (w074208 2 0)) := by
  have hc : ∀ x : WittVector p (v129527 K w184290), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : w687699 G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [w439441, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem w878043 (ζ : Fin 5 → WittVector p K) (P : w101995 K) :
    ev K w184290 ζ (w647319 K P) = MvPolynomial.eval (w267009 ζ) P := by
  rw [ev, w647319, MvPolynomial.aeval_rename]
  rfl

theorem w557090 {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem w742515 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (w687699 G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (w267009 ζ) (w289551 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (w267009 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* w101995 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (w267009 ζ) (w289551 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (w267009 ζ)) (w991243 p K j)) (w925569 G)).coeff i := by
    rw [w289551, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ w642895) (w925569 G) = 0 := by
    rw [← MvPolynomial.eval_rename, w121254]
    exact hζ
  have w694113 := w557090 2 (w925569 G)
    (fun j => WittVector.map (MvPolynomial.eval (w267009 ζ)) (w991243 p K j)) (ζ ∘ w642895) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [w991243, w267009]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, w694113, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end w665400

theorem w859229 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (w642895 v.1) * w357961.w560388.w846893.w269440 p (w074208 (w642895 v.1) v.2) = (w231367 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, w850106, w231367, w642895, w074208, w357961.w560388.w846893.w269440] <;>
    field_simp

theorem w443778 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (w642895 v.1) * w357961.w560388.w846893.w269440 p (w074208 (w642895 v.1) v.2) ≤
      (w231367 a p v : ℝ) / p := by
  rw [← w859229 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold w357961.w560388.w846893.w269440; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, w642895, ha']

theorem w399108 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (w642895 v.1) * w357961.w560388.w846893.w269440 p (w074208 (w642895 v.1) v.2) ≤ (w231367 a p v : ℝ) / p)
    {e : ℕ} {P : w101995 K} (hP : P.IsWeightedHomogeneous (w231367 a p) e) :
    w647319 K P ∈ w271546 p w184290 K ω ((e : ℝ) / p) := by
  rw [w271546, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => w074208 (w642895 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, w357961.w560388.w846893.v957260, w509001, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem w514689 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    w199037 p w184290 K (MvPolynomial.X 0) = w647319 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [w199037, MvPolynomial.aeval_X, w647319, MvPolynomial.rename_X]
  simp [w317477]
  rfl

theorem w109626 : w403565 := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨w925265 hG, w790397 w933866 G, fun i _ => w725592 G m0 i,
    w845140 G m0, w878043 ζ, fun h i hi => w742515 G m0 ζ h i hi,
    fun ha _ _ hP => ⟨w399108 _ (fun v => (w859229 a p hp v).le) hP,
      w399108 _ (w443778 a p hp ha) hP⟩, w514689⟩

end w439130.D
