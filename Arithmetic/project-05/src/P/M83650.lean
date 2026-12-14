module
public import P.M24853
public import P.M42907
public import P.M44924
public import P.M72554
public import P.M61191

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944.v249888
open NumberField Height Module MvPolynomial w439130.V w439130.V.w618655 w870462

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {Y : Type} [Fintype Y] {n : ℕ}

abbrev v185394 (γ : Type) (r : ℕ) (Y : Type) (n : ℕ) : Type := (γ ⊕ Fin (r + 1)) ⊕ (Y × Fin n)

def v157218 (c : γ → k) (ξ : Fin (r + 1) → K) (y : Y → Fin n → K) : v185394 γ r Y n → K :=
  Sum.elim (Sum.elim (fun j => algebraMap k K (c j)) ξ) fun p => y p.1 p.2

def v456095 (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : Finset (v185394 γ r Y n) :=
  (U.disjSum T).map ⟨Sum.inl, Sum.inl_injective⟩

def w768681 (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : U ⊕ T ≃ v456095 U T Y n :=
  Equiv.ofBijective (fun a => ⟨.inl (Sum.map Subtype.val Subtype.val a), by cases a <;> simp [v456095]⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
        first | exact absurd h' id | (congr 1; exact Subtype.ext h')
    · rintro ⟨x, hx⟩
      simp only [v456095, Finset.mem_map, Finset.mem_disjSum, Function.Embedding.coeFn_mk] at hx
      obtain ⟨x, (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩ := hx
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩)

variable {c : γ → k} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem w999185 (y : Y → Fin n → K) (a : U ⊕ T) :
    v157218 c ξ y (w768681 U T Y n a) = w970900 c U ξ T a := by
  cases a <;> rfl

theorem w347543 (y : Y → Fin n → K) :
    (fun t : v456095 U T Y n => v157218 c ξ y t) = w970900 c U ξ T ∘ (w768681 U T Y n).symm := by
  funext t
  obtain ⟨a, rfl⟩ := (w768681 U T Y n).surjective t
  simp [w999185]

private theorem w903527 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem w446235 {g : ℕ} {τ τ' R : Type} [CommRing R] {v : τ → R} (e : τ' ≃ τ) {x : R}
    (h : w854558 g v x) : w854558 g (v ∘ e) x := by
  obtain ⟨H, h0, hb, he⟩ := h
  have hf : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    w903527 hf hb, ?_⟩
  have hc : (fun o : Option τ' => o.elim x (v ∘ e)) ∘ Option.map e.symm = fun o => o.elim x v := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc, he]

theorem w689767 {τ : Type} {v : τ → K} (w573381 : AlgebraicIndependent ℚ v) {e : ℕ} {x : K}
    (hx : w854558 e v x) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  obtain ⟨w455305, hp0, hpx⟩ := v074912.w323727.w592472 w573381 hx
  let f : Algebra.adjoin ℚ (Set.range v) →+* IntermediateField.adjoin ℚ (Set.range v) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range v))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨w455305.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem w268920 {β : Type} (d : β → Derivation ℚ K K) (s : Finset β) (a : β → K) (x : K) :
    (∑ b ∈ s, a b • d b) x = ∑ b ∈ s, a b * d b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem v511997 {F : Type} [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  rw [v294081.val, dif_pos z.A.one_mem]
  exact map_one z.φ

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {o : Fin (r + 1)}

theorem w149267 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) {Φ : ω.w126505 o ξ}
    (hT : Φ.n = T.card) (hind : AlgebraicIndependent ℚ (w970900 c U ξ T)) (y : Y → Fin Φ.n → K)
    (hy0 : ∀ f m, y f m ≠ 0) {m : ℕ}
    (hm : Fintype.card (v185394 γ r Y Φ.n) + 2 ≤ m)
    (w240261 : ∀ i, w854558 m (w970900 c U ξ T) (v157218 c ξ y i)) :
    ∃ (P : w351061.Pair) (w886509 : Fin P.n → Fin (P.M + 1)) (emb : P.K →+* K) (e : Fin P.n ≃ U ⊕ T)
      (u : Y → Fin P.n → P.K) (σ : T ≃ Fin Φ.n),
      Function.Injective emb ∧ w260337 (G m) P w886509 ∧ w798481.w360299 P w886509 ∧
      (∀ i, emb (P.x (w886509 i)) = w970900 c U ξ T (e i)) ∧
      (∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F),
        logHeight (fun b => z.val (emb (P.x b))) ≤ ∑ i, logHeight₁ (z.val (v157218 c ξ y i))) ∧
      (∀ f s, w913216 1 P.x (u f s)) ∧
      (∀ f s, (∃ j : U, emb (u f s) = algebraMap k K (c j)) ∨ ∃ m, emb (u f s) = y f m) ∧
      ∀ f, w432388 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * emb (P.w965591 (u f)) := by
  classical
  haveI := w793169.w778057 (k := k) (K := K)
  have hrange : Set.range (fun t : v456095 U T Y Φ.n => v157218 c ξ y t) = Set.range (w970900 c U ξ T) := by
    rw [w347543, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have w715128 : AlgebraicIndependent ℚ fun t : v456095 U T Y Φ.n => v157218 c ξ y t := by
    rw [w347543]
    exact hind.comp _ (w768681 U T Y Φ.n).symm.injective
  have w695741 : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (w970900 c U ξ T))) (v157218 c ξ y i) :=
    fun i => w689767 hind (w240261 i)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : v456095 U T Y Φ.n => v157218 c ξ y t))
      (v157218 c ξ y i) := by
    rw [hrange]
    exact w695741
  obtain ⟨w107538, w637352⟩ := w326537 (v157218 c ξ y) (v456095 U T Y Φ.n) w715128 halg
  have w520122 : ∀ i, w854558 m (fun t : v456095 U T Y Φ.n => v157218 c ξ y t) (v157218 c ξ y i) := fun i => by
    rw [w347543]
    exact w446235 (w768681 U T Y Φ.n).symm (w240261 i)
  have w982678 := w477733 hL hG (v157218 c ξ y) (v456095 U T Y Φ.n) w107538 m hm w715128 w520122
  have w721131 : ∀ i, v157218 c ξ y i ≠ 0 →
      ((v812463 (v157218 c ξ y) ((Fintype.equivFin (v185394 γ r Y Φ.n) i).succ) : _) : K) = v157218 c ξ y i := by
    intro i hi
    simp [v812463, w335607, v958394, hi]
  have w559697 : ∀ s, v157218 c ξ y ((v456095 U T Y Φ.n).equivFin.symm s) =
      w970900 c U ξ T ((w768681 U T Y Φ.n).symm ((v456095 U T Y Φ.n).equivFin.symm s)) :=
    fun s => congrFun (w347543 y) _
  have w022101 : ∀ s, v157218 c ξ y ((v456095 U T Y Φ.n).equivFin.symm s) ≠ 0 := fun s => by
    rw [w559697]; exact hind.ne_zero _
  have w855606 : ∀ s, ∃ D : Derivation ℚ K K, ∀ x : gen (v157218 c ξ y),
      D (algebraMap (gen (v157218 c ξ y)) K x) = algebraMap (gen (v157218 c ξ y)) K (w107538 s x) :=
    fun s => w671996.w924966 (w107538 s)
  choose w063846 w378312 using w855606
  have w610538 : ∀ s' s, w063846 s (v157218 c ξ y ((v456095 U T Y Φ.n).equivFin.symm s')) = if s' = s then 1 else 0 := by
    intro s' s
    have h := congrArg (algebraMap (gen (v157218 c ξ y)) K) (w637352 s' s)
    have hx : algebraMap (gen (v157218 c ξ y)) K ((w258928 (v157218 c ξ y) w107538).x (w037091 (v456095 U T Y Φ.n) s')) =
        v157218 c ξ y ((v456095 U T Y Φ.n).equivFin.symm s') := w721131 _ (w022101 s')
    have h2 := (w378312 s ((w258928 (v157218 c ξ y) w107538).x (w037091 (v456095 U T Y Φ.n) s'))).trans h
    rw [hx] at h2
    rw [h2]
    by_cases hs : s' = s
    · rw [if_pos hs]
      exact (congrArg (algebraMap (gen (v157218 c ξ y)) K) (if_pos hs)).trans (map_one _)
    · rw [if_neg hs]
      exact (congrArg (algebraMap (gen (v157218 c ξ y)) K) (if_neg hs)).trans (map_zero _)
  set e : Fin (v456095 U T Y Φ.n).card ≃ U ⊕ T := (v456095 U T Y Φ.n).equivFin.symm.trans (w768681 U T Y Φ.n).symm
    with he
  have w800145 : ∀ s, v157218 c ξ y ((v456095 U T Y Φ.n).equivFin.symm s) = w970900 c U ξ T (e s) := w559697
  have w859004 : ∀ a b, w063846 (e.symm b) (w970900 c U ξ T a) = if a = b then 1 else 0 := by
    intro a b
    have h := w610538 (e.symm a) (e.symm b)
    rw [w800145, Equiv.apply_symm_apply] at h
    rw [h]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  have hchain : ∀ i (x : K), IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (w970900 c U ξ T))) x →
      Φ.D i x = ∑ t : T, Φ.D i (ξ t) * w063846 (e.symm (.inr t)) x := by
    intro i x hx
    let w387423 : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ - ∑ a : U ⊕ T, Φ.D i (w970900 c U ξ T a) • w063846 (e.symm a)
    have w296089 : w387423 x = 0 := by
      refine w671996.w715105 (E := ℚ) (C := K) (K := K) w387423 ?_ hx
      rintro _ ⟨a, rfl⟩
      simp only [w387423, Derivation.sub_apply, w268920, w859004, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Derivation.coe_restrictScalars, sub_self]
    have h : Φ.D i x - ∑ a, Φ.D i (w970900 c U ξ T a) * w063846 (e.symm a) x = 0 := by
      rw [← w268920]
      exact w296089
    rw [sub_eq_zero.1 h, Fintype.sum_sum_type]
    simp [w970900]
  obtain ⟨σ₀⟩ : Nonempty (T ≃ Fin Φ.n) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])⟩
  obtain ⟨u, w428303⟩ : ∃ u : Y → Fin (v456095 U T Y Φ.n).card → gen (v157218 c ξ y), u = fun f s =>
      v812463 (v157218 c ξ y) ((Fintype.equivFin (v185394 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ) := ⟨_, rfl⟩
  have hc0 : ∀ j : U, algebraMap k K (c j) ≠ 0 := fun j => hind.ne_zero (.inl j)
  have hu : ∀ f s, algebraMap (gen (v157218 c ξ y)) K (u f s) =
      Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) (e s) := by
    intro f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [w428303]
    dsimp only
    rw [ha]
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, IntermediateField.algebraMap_apply]
      exact w721131 (Sum.inl (Sum.inl j.1)) (hc0 j)
    | inr t =>
      simp only [Sum.elim_inr, IntermediateField.algebraMap_apply]
      exact w721131 (Sum.inr (f, σ₀ t)) (show y f (σ₀ t) ≠ 0 from hy0 f (σ₀ t))
  refine ⟨w258928 (v157218 c ξ y) w107538, w037091 (v456095 U T Y Φ.n), algebraMap (gen (v157218 c ξ y)) K, e, u, σ₀,
    (algebraMap (gen (v157218 c ξ y)) K).injective, w982678, w637352, fun i => (w721131 _ (w022101 i)).trans (w800145 i),
    ?_, ?_, ?_, ?_⟩
  ·
    intro F _ _ z
    refine (w439130.V.w159965.w243799 _).trans ?_
    rw [Fin.sum_univ_succ]
    have h0 : algebraMap (gen (v157218 c ξ y)) K ((w258928 (v157218 c ξ y) w107538).x 0) = 1 := by
      show w335607 (v157218 c ξ y) 0 = 1
      simp [w335607]
    erw [h0]
    rw [v511997, logHeight₁_one, zero_add]
    refine le_of_eq_of_le (Equiv.sum_comp (Fintype.equivFin (v185394 γ r Y Φ.n)) (fun b =>
      logHeight₁ (z.val (algebraMap (gen (v157218 c ξ y)) K ((w258928 (v157218 c ξ y) w107538).x b.succ))))).symm
      (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : v157218 c ξ y i = 0
    · have h1 : algebraMap (gen (v157218 c ξ y)) K
          ((w258928 (v157218 c ξ y) w107538).x ((Fintype.equivFin (v185394 γ r Y Φ.n)) i).succ) = 1 := by
        show w335607 (v157218 c ξ y) ((Fintype.equivFin (v185394 γ r Y Φ.n)) i).succ = 1
        simp [w335607, v958394, hi]
      rw [h1, v511997, logHeight₁_one]
      exact zero_le_logHeight₁ _
    · exact le_of_eq (congrArg (fun x => logHeight₁ (z.val x)) (w721131 i hi))
  ·
    intro f s
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ((w258928 (v157218 c ξ y) w107538).M + 1), u f s = (w258928 (v157218 c ξ y) w107538).x b₀ :=
      ⟨(Fintype.equivFin (v185394 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ,
        by rw [w428303]; rfl⟩
    refine ⟨X b₀, 1, ⟨by simp, by rw [support_X]; simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [hb₀, map_one, one_mul, aeval_X]
  ·
    intro f s
    have h := hu f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [ha] at h
    cases a with
    | inl j => exact .inl ⟨j, h⟩
    | inr t => exact .inr ⟨σ₀ t, h⟩
  ·
    intro f
    have w463900 : algebraMap (gen (v157218 c ξ y)) K ((w258928 (v157218 c ξ y) w107538).w965591 (u f)) =
        (Matrix.of fun a b : U ⊕ T => w063846 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det := by
      show algebraMap (gen (v157218 c ξ y)) K (Matrix.of fun i j => w107538 j (u f i) / u f i).det = _
      rw [RingHom.map_det]
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      have h1 := hu f (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
      rw [← h1]
      exact congrArg (· / _) (w378312 (e.symm b) (u f (e.symm a))).symm
    have w150941 : (Matrix.of fun a b : U ⊕ T => w063846 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det =
        (∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => w063846 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det := by
      set N := Matrix.of fun a b : U ⊕ T => w063846 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a with hN
      have h12 : N.toBlocks₁₂ = 0 := by
        ext j t
        have h := w859004 (.inl j) (.inr t)
        simp only [w970900, Sum.elim_inl] at h
        simp [N, Matrix.toBlocks₁₂, h]
      have w206190 : N.toBlocks₁₁ = Matrix.diagonal fun j : U => (algebraMap k K (c j))⁻¹ := by
        ext j j'
        have h := w859004 (.inl j) (.inl j')
        simp only [w970900, Sum.elim_inl] at h
        by_cases hj : j = j'
        · subst hj
          simp [N, Matrix.toBlocks₁₁, h]
        · simp [N, Matrix.toBlocks₁₁, h, hj]
      have w209487 : N.toBlocks₂₂ = Matrix.of fun t t' : T => w063846 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t) := by
        ext t t'
        simp [N, Matrix.toBlocks₂₂]
      rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂, w206190, w209487, Matrix.det_diagonal]
    have w984976 : w432388 Φ (y f) =
        (Matrix.of fun t t' : T => w063846 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det *
          (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det := by
      have hB : (Matrix.of fun m i' : Fin Φ.n => w063846 (e.symm (.inr (σ₀.symm i'))) (y f m) / y f m) =
          (Matrix.of fun t t' : T => w063846 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).submatrix σ₀.symm σ₀.symm := by
        ext m i'
        simp
      rw [← Matrix.det_submatrix_equiv_self σ₀.symm
        (Matrix.of fun t t' : T => w063846 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)), ← hB, ← Matrix.det_mul]
      unfold w432388
      congr 1
      ext m i
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hchain i (y f m) (w695741 (.inr (f, m))), Finset.sum_div, ← σ₀.symm.sum_comp]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have w728137 : (∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hc0 j)
    have key : w432388 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * ((∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => w063846 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
      rw [w984976]
      calc _ = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
            (((∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹) *
              (Matrix.of fun t t' : T => w063846 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
            rw [w728137]; ring
        _ = _ := by ring
    rw [← w150941, ← w463900] at key
    exact key

end w387988.w430892.w515944.v249888
