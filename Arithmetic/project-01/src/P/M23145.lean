import P.M94713

noncomputable section

open MvPolynomial
open scoped Matrix

namespace w675311

namespace w029086

variable {N : ℕ} {A : Type} [CommRing A]

def sig (M : Matrix (Fin N) (Fin N) A) : v288669 N A →+* v288669 N A :=
  (aeval (fun i => ∑ j, C (M i j) * X j) : v288669 N A →ₐ[A] v288669 N A).toRingHom

lemma w164203 (M : Matrix (Fin N) (Fin N) A) (F : v288669 N A) : sig M F = w341306.subst M F := rfl

lemma w222916 (M : Matrix (Fin N) (Fin N) A) (a : A) : sig M (C a) = C a := by
  rw [w164203, w341306.subst, aeval_C]
  rfl

lemma v872417 (M : Matrix (Fin N) (Fin N) A) (l : Fin N) :
    w341306.subst M (X l : v288669 N A) = ∑ j, C (M l j) * X j := by
  simp [w341306.subst]

lemma w800822 (g : GL (Fin N) A) (I : Ideal (v288669 N A)) : move g I = I.map (sig g.val) := rfl

lemma comp (w582664 : w341306.w711768) (M M' : Matrix (Fin N) (Fin N) A) (F : v288669 N A) :
    w341306.subst M' (w341306.subst M F) = w341306.subst (M * M') F := (w582664 N A F).2.1 M M'

lemma w297834 (w582664 : w341306.w711768) (g : GL (Fin N) A) (F : v288669 N A) :
    w341306.subst g⁻¹.val (w341306.subst g.val F) = F := by
  rw [comp w582664, Units.mul_inv, (w582664 N A F).1]

lemma v637588 (w582664 : w341306.w711768) (g : GL (Fin N) A) (F : v288669 N A) :
    w341306.subst g.val (w341306.subst g⁻¹.val F) = F := by
  rw [comp w582664, Units.inv_mul, (w582664 N A F).1]

lemma w618170 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) (f : v288669 N A) :
    f ∈ move g I ↔ w341306.subst g⁻¹.val f ∈ I := by
  rw [w800822]
  constructor
  · intro hf
    have hle : I.map (sig g.val) ≤ I.comap (sig g⁻¹.val) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, w164203, w164203, w297834 w582664]
      exact hp
    have h2 := hle hf
    rwa [Ideal.mem_comap, w164203] at h2
  · intro hf
    have h2 := Ideal.mem_map_of_mem (sig g.val) hf
    rwa [w164203, v637588 w582664] at h2

lemma w395914 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) (f : v288669 N A) :
    w341306.subst g.val f ∈ move g I ↔ f ∈ I := by
  rw [w618170 w582664, w297834 w582664]

lemma w194015 (w582664 : w341306.w711768) (I : Ideal (v288669 N A)) : move 1 I = I := by
  ext f
  rw [w618170 w582664, inv_one, Units.val_one, (w582664 N A f).1]

lemma w915276 (w582664 : w341306.w711768) (g h : GL (Fin N) A) (I : Ideal (v288669 N A)) :
    move h (move g I) = move (g * h) I := by
  ext f
  rw [w618170 w582664, w618170 w582664, w618170 w582664, comp w582664, mul_inv_rev, Units.val_mul]

def v345744 {R : Type} [CommRing R] (I : Ideal R) (F : R) : Ideal R where
  carrier := {p | p * F ∈ I}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * F ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  zero_mem' := by
    show (0 : R) * F ∈ I
    rw [zero_mul]
    exact I.zero_mem
  smul_mem' := fun c p hp => by
    show c • p * F ∈ I
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left c hp

lemma w570589 {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (F : R) (y a : ι → R)
    (hy : ∀ j, ∃ e : ℕ, y j ^ e * F ∈ I) : ∃ e : ℕ, (∑ j, a j * y j) ^ e * F ∈ I := by
  have hr : (∑ j, a j * y j) ∈ (v345744 I F).radical := by
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    obtain ⟨e, he⟩ := hy j
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical (show y j ^ e ∈ v345744 I F from he))
  obtain ⟨e, he⟩ : ∃ e : ℕ, (∑ j, a j * y j) ^ e ∈ v345744 I F := hr
  exact ⟨e, he⟩

lemma v906502 (w582664 : w341306.w711768) (g : GL (Fin N) A) (l : Fin N) :
    (X l : v288669 N A) = ∑ j, C (g.val l j) * w341306.subst g⁻¹.val (X j) := by
  calc (X l : v288669 N A) = w341306.subst g⁻¹.val (w341306.subst g.val (X l)) := (w297834 w582664 g _).symm
    _ = _ := by
      rw [v872417]
      simp only [← w164203, map_sum, map_mul, w222916]

lemma w165615 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) :
    v609327 (move g I) = move g (v609327 I) := by
  ext f
  rw [w618170 w582664 g (v609327 I)]
  have key : ∀ (l : Fin N) (e : ℕ), X l ^ e * f ∈ move g I ↔
      w341306.subst g⁻¹.val (X l) ^ e * w341306.subst g⁻¹.val f ∈ I := by
    intro l e
    simp only [w618170 w582664, ← w164203, map_mul, map_pow]
  show (∀ l, ∃ e : ℕ, X l ^ e * f ∈ move g I) ↔ ∀ l, ∃ e : ℕ, X l ^ e * w341306.subst g⁻¹.val f ∈ I
  simp only [key]
  constructor
  · intro h l
    rw [v906502 w582664 g l]
    exact w570589 I _ (fun j => w341306.subst g⁻¹.val (X j)) (fun j => C (g.val l j)) h
  · intro h l
    rw [v872417]
    exact w570589 I _ X (fun j => C (g⁻¹.val l j)) h

lemma w422380 (g : GL (Fin N) A) {J : Type} (G : J → v288669 N A) :
    gen (fun j => w341306.subst g.val (G j)) = move g (gen G) := by
  unfold gen
  rw [w800822, Ideal.map_span, ← Set.range_comp]
  try rfl

lemma w052304 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) {B : Type} [CommRing B]
    (ψ : A →+* B) : (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ)) := by
  rw [w800822, w800822, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun F => ((w582664 N A F).2.2.2.2.2.1 B ψ).1 g.val

lemma w891166 {k : Type} [CommRing k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (F : v288669 N A) : eval₂ φ x (w341306.subst M F) = eval₂ φ ((M.map φ) *ᵥ x) F := by
  have h : (eval₂Hom φ x).comp (sig M) = eval₂Hom φ ((M.map φ) *ᵥ x) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [w222916]
    · simp [w164203, v872417, Matrix.mulVec, dotProduct]
  exact congrArg (fun r : v288669 N A →+* k => r F) h

lemma w469265 {k : Type} [CommRing k] (u : GL (Fin N) k) (x : Fin N → k) :
    u.val *ᵥ x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, Matrix.mulVec_zero])
  · intro h hx
    apply h
    have : u⁻¹.val *ᵥ (u.val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, hx, Matrix.mulVec_zero]

lemma w050458 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) : w662836 (move g I) φ x ↔ w662836 I φ ((g.val.map φ) *ᵥ x) := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  unfold w662836
  rw [← hu, w469265]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h _ ((w395914 w582664 g I f).2 hf)
    rwa [w891166, ← hu] at this
  · rw [← v637588 w582664 g f, w891166, ← hu]
    exact h _ ((w618170 w582664 g I f).1 hf)

lemma v113546 (w582664 : w341306.w711768) {k : Type} [Field k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A)
    (x w : Fin N → k) (F : v288669 N A) : ∑ i, eval₂ φ x (pderiv i (w341306.subst M F)) * w i =
      ∑ i, eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) * ((M.map φ) *ᵥ w) i := by
  have h1 : ∀ j, eval₂ φ x (pderiv j (w341306.subst M F)) =
      ∑ i, M.map φ i j * eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) := by
    intro j
    have := (w582664 N k (map φ F)).2.2.2.2.2.2.2.1 (M.map φ) x j
    rw [← ((w582664 N A F).2.2.2.2.2.1 k φ).1 M] at this
    simpa only [pderiv_map, eval_map] using this
  simp only [h1, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma w149346 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) {k : Type} [Field k]
    (φ : A →+* k) (x w : Fin N → k) : w ∈ v466447 (move g I) φ x ↔
      (g.val.map φ) *ᵥ w ∈ v466447 I φ ((g.val.map φ) *ᵥ x) := by
  simp only [v466447, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    have := h _ ((w395914 w582664 g I f).2 hf)
    rwa [v113546 w582664] at this
  · intro h f hf
    rw [← v637588 w582664 g f, v113546 w582664]
    exact h _ ((w618170 w582664 g I f).1 hf)

lemma w911284 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) (hI : w678714 I) :
    w678714 (move g I) := by
  intro k _ _ φ l hl
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  have h2 : l ᵥ* u⁻¹.val = 0 := by
    refine hI k φ _ fun y hy => ?_
    have hx : w662836 (move g I) φ (u⁻¹.val *ᵥ y) := by
      rw [w050458 w582664, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hy
    have h3 := hl _ hx
    change l ⬝ᵥ (u⁻¹.val *ᵥ y) = 0 at h3
    change (l ᵥ* u⁻¹.val) ⬝ᵥ y = 0
    rwa [Matrix.dotProduct_mulVec] at h3
  calc l = (l ᵥ* u⁻¹.val) ᵥ* u.val := by
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    _ = 0 := by rw [h2, Matrix.zero_vecMul]

lemma w378918 (c q : v288669 N A) (e D : ℕ) (hq : q.IsHomogeneous e) :
    homogeneousComponent (D + e) (c * q) = homogeneousComponent D c * q := by
  have step : ∀ i, homogeneousComponent (D + e) (homogeneousComponent i c * q) =
      if D = i then homogeneousComponent i c * q else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := D + e) (n := i + e) (p := homogeneousComponent i c * q)
      ((homogeneousComponent_isHomogeneous i c).mul hq)]
    by_cases h : D = i
    · simp [h]
    · simp [h]
  conv_lhs => rw [← sum_homogeneousComponent (φ := c), Finset.sum_mul, map_sum]
  simp only [step, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : D < c.totalDegree + 1
  · rw [if_pos h]
  · rw [if_neg h, homogeneousComponent_eq_zero (n := D) (φ := c) (by omega), zero_mul]

lemma w352245 (w582664 : w341306.w711768) (g : GL (Fin N) A) (I : Ideal (v288669 N A)) (hs : v609327 I = I)
    (hI : w958147 I) : w958147 (move g I) := by
  intro e gg hgg hcomp
  obtain ⟨y, hy⟩ : ∃ y : Fin N → v288669 N A, ∀ l, y l = w341306.subst g⁻¹.val (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → v288669 N A, ∀ l, h l = w341306.subst g⁻¹.val (gg l) := ⟨_, fun _ => rfl⟩
  have hyh : ∀ l, (y l ^ e).IsHomogeneous e := fun l => by
    have := ((w582664 N A (X l)).2.2.1 g⁻¹.val 1 (isHomogeneous_X (R := A) l)).pow e
    rw [hy l]
    simpa only [one_mul] using this
  have w502788 : ∀ l, (h l).IsHomogeneous (e + 1) := fun l => by
    rw [hh l]
    exact (w582664 N A (gg l)).2.2.1 g⁻¹.val (e + 1) (hgg l)
  have w178158 : ∀ m, (X m : v288669 N A) = ∑ l, C (g.val m l) * y l := fun m => by
    simp only [hy]
    exact v906502 w582664 g m
  have w009678 : ∀ l l', y l' ^ e * h l - y l ^ e * h l' ∈ I := fun l l' => by
    have := (w618170 w582664 g I _).1 (hcomp l l')
    simp only [hy, hh]
    simpa only [← w164203, map_sub, map_mul, map_pow] using this
  have hK : ∀ m, ∃ w465394 : ℕ, (X m : v288669 N A) ^ w465394 ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    obtain ⟨w465394, h0⟩ := w570589 (Ideal.span (Set.range fun l => y l ^ e)) 1 y (fun l => C (g.val m l))
      (fun j => ⟨e, by rw [mul_one]; exact Ideal.subset_span ⟨j, rfl⟩⟩)
    exact ⟨w465394, by rw [w178158 m]; simpa only [mul_one] using h0⟩
  choose w465394 w076856 using hK
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = e + ∑ m, w465394 m := ⟨_, rfl⟩
  have heE : e ≤ E := by omega
  have w152082 : ∀ m, (X m : v288669 N A) ^ E ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    have h1 : w465394 m ≤ E := by
      rw [hE]
      exact Nat.le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (w465394 i)) (Finset.mem_univ m))
        (Nat.le_add_left _ _)
    rw [← Nat.sub_add_cancel h1, pow_add]
    exact Ideal.mul_mem_left _ _ (w076856 m)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun (R := v288669 N A)).1 (w152082 m)
  obtain ⟨c', w873122⟩ : ∃ c' : Fin N → Fin N → v288669 N A,
      ∀ m l, c' m l = homogeneousComponent (E - e) (c m l) := ⟨_, fun _ _ => rfl⟩
  have hc' : ∀ m, (X m : v288669 N A) ^ E = ∑ l, c' m l * y l ^ e := fun m => by
    have h1 := congrArg (fun p => homogeneousComponent E p) (hc m)
    try dsimp only at h1
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow (R := A) m E), map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key := w378918 (c m l) (y l ^ e) e (E - e) (hyh l)
    rw [Nat.sub_add_cancel heE] at key
    rw [smul_eq_mul, key, w873122]
  obtain ⟨G', hG'⟩ : ∃ G' : Fin N → v288669 N A, ∀ m, G' m = ∑ l, c' m l * h l := ⟨_, fun _ => rfl⟩
  have hG : ∀ m, (G' m).IsHomogeneous (E + 1) := fun m => by
    have := IsHomogeneous.sum Finset.univ (fun l => c' m l * h l) (E - e + (e + 1))
      (fun l _ => by rw [w873122]; exact (homogeneousComponent_isHomogeneous _ _).mul (w502788 l))
    rw [hG' m]
    rwa [show E - e + (e + 1) = E + 1 by omega] at this
  have hU : ∀ m l, ∑ l', c' m l' * (y l' ^ e * h l - y l ^ e * h l') =
      X m ^ E * h l - y l ^ e * G' m := by
    intro m l
    rw [hc' m, hG' m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hUI : ∀ m l, X m ^ E * h l - y l ^ e * G' m ∈ I := fun m l => by
    rw [← hU m l]
    exact sum_mem fun l' _ => I.mul_mem_left _ (w009678 l l')
  have compat : ∀ m m', X m' ^ E * G' m - X m ^ E * G' m' ∈ I := fun m m' => by
    have eq : X m' ^ E * G' m - X m ^ E * G' m' =
        ∑ l, c' m l * (X m' ^ E * h l - y l ^ e * G' m') := by
      rw [hc' m, hG' m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_mem fun l _ => I.mul_mem_left _ (hUI m' l)
  obtain ⟨w085608, w029106, w812764⟩ := hI E G' hG compat
  have hl : ∀ l, h l - y l ^ e * w085608 ∈ I := fun l => by
    rw [← hs]
    show ∀ m, ∃ u : ℕ, X m ^ u * (h l - y l ^ e * w085608) ∈ I
    intro m
    refine ⟨E, ?_⟩
    have eq : X m ^ E * (h l - y l ^ e * w085608) =
        (X m ^ E * h l - y l ^ e * G' m) + y l ^ e * (G' m - X m ^ E * w085608) := by ring
    rw [eq]
    exact I.add_mem (hUI m l) (I.mul_mem_left _ (w812764 m))
  refine ⟨w341306.subst g.val w085608, (w582664 N A w085608).2.2.1 g.val 1 w029106, fun l => ?_⟩
  have e1 : w341306.subst g⁻¹.val (gg l - X l ^ e * w341306.subst g.val w085608) = h l - y l ^ e * w085608 := by
    rw [hh l, hy l]
    conv_rhs => rw [← w297834 w582664 g w085608]
    simp only [← w164203, map_sub, map_mul, map_pow]
  rw [w618170 w582664, e1]
  exact hl l

end w029086

theorem w451080 : w341306.w711768 → w582685 := by
  intro w582664
  unfold w582685
  intro N A _ I g
  exact ⟨w029086.w194015 w582664 I, fun f => w029086.w395914 w582664 g I f, fun h => w029086.w915276 w582664 g h I,
    w029086.w165615 w582664 g I, fun J G => w029086.w422380 g G, fun B _ ψ => w029086.w052304 w582664 g I ψ,
    fun k _ φ x => ⟨w029086.w050458 w582664 g I φ x, fun w => w029086.w149346 w582664 g I φ x w⟩,
    w029086.w911284 w582664 g I, fun hs hI => w029086.w352245 w582664 g I hs hI⟩

end w675311
