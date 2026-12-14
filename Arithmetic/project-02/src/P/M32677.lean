module
public import P.M89780
public import P.M00459
public import P.M42115
public import P.M59497
public import P.M53379
public import P.M42211
public import P.M60378
public import P.M41768
public import P.M79528
public import P.M57073
public import P.M03844
public import P.M25722
public import P.M01468

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655


private theorem w244170 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, w152520, w954584, w708344⟩ := hx
  exact ⟨H, w152520, w954584.mono h, w708344⟩

private theorem w104209 {τ A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (v : τ → A) (p : MvPolynomial τ ℤ) : f (aeval v p) = aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w307077 {B κ κ' : Type} [CommRing B] (f : κ → κ') (v : κ' → B)
    (R : Polynomial (MvPolynomial κ ℤ)) (z : B) :
    (R.map (rename f).toRingHom).eval₂ (aeval v).toRingHom z = R.eval₂ (aeval (v ∘ f)).toRingHom z := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [aeval_rename]

private theorem w786900 {E : Type} [Field E] (τ : E ≃+* E) {z : E} (h : τ z = z) (c : ℕ) :
    (τ ^ c) z = z := by
  rw [w320174.w539989]
  exact Function.iterate_fixed h c

private theorem w825370 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (η : n → Ω) (hη : ∀ l, η l ∈ A) : w309589 E η fun l => φ ⟨η l, hη l⟩ := by
  intro p hp
  have h1 : aeval (fun l => (⟨η l, hη l⟩ : A)) p = 0 := by
    apply Subtype.val_injective
    rw [← A.val_apply, ← w883088.w075495, ZeroMemClass.coe_zero]
    exact hp
  rw [w883088.w075495 φ (fun l => (⟨η l, hη l⟩ : A)) p, h1, map_zero]

private theorem w869576 {Ω τ P : Type} [Field Ω] [CharZero Ω] [Fintype τ] [Finite P]
    (y : τ → Ω) (z : P → Ω) (hz : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z j)) :
    ∃ t : Finset P, t.card ≤ Fintype.card τ ∧
      ∀ x : Ω, IsAlgebraic (gen z) x → IsAlgebraic (gen fun s : t => z s) x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨t, -, hind, w257393, -⟩ := w651656.w149056 (E := ℚ) (Empty.elim : Empty → Ω) z Finset.univ
    (Empty.elim : Empty → Ω) algebraicIndependent_empty_type algebraicIndependent_empty_type fun c => c.elim
  have he : Set.range (Empty.elim : Empty → Ω) = ∅ := Set.range_eq_empty _
  have hrange : Set.range (Sum.elim (Empty.elim : Empty → Ω) fun s : t => z s) = Set.range fun s : t => z s := by
    rw [Set.Sum.elim_range, he, Set.empty_union]
  have hgen : Set.range (Empty.elim : Empty → Ω) ∪ z '' ↑(Finset.univ : Finset P) = Set.range z := by
    rw [he, Set.empty_union, Finset.coe_univ, Set.image_univ]
  have w105903 : AlgebraicIndependent ℚ fun s : t => z s := hind.comp Sum.inr Sum.inr_injective
  refine ⟨t, ?_, fun x hx => ?_⟩
  ·
    let M := AlgebraicIndependent.matroid ℚ Ω
    have hI : M.Indep (Set.range fun s : t => z s) := AlgebraicIndependent.matroid_indep_iff.2 w105903.to_subtype_range
    have hsub : (Set.range fun s : t => z s) ⊆ M.closure (Set.range y) := by
      rintro _ ⟨c, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hz c)
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (M.eRk_le_encard _)
    rw [w105903.injective.encard_range] at h2
    have h3 : (Set.range y).encard ≤ ENat.card τ := by
      rw [← Set.image_univ, ← Set.encard_univ]
      exact Set.encard_image_le _ _
    have h4 := h2.trans h3
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h4
    exact_mod_cast h4
  · have h := w257393 x (by rw [hgen]; exact hx)
    rwa [hrange] at h


theorem w664060 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w147258 : w180140 G) (S : w192698)
    {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {ι κ : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (w698149 : ι → S.E)
    (m : ℕ) (hind : AlgebraicIndependent ℚ fun t : T' => W t) (hsize : ∀ i, w854558 m (fun t : T' => W t) (W i))
    (hspec : w309589 S.E W w698149)
    (w132038 : ∀ h : MvPolynomial ι ℤ, v992012 (G^[50] m) h → aeval W h ≠ 0 → aeval w698149 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hr : S.r + 1 ≤ m) (σ : S.E ≃ₐ[S.k] S.E) (s : Ω₁ ≃+* Ω₁) (a b : κ → ι)
    (hab : ∀ j, w698149 (b j) = σ (w698149 (a j))) (hs : ∀ j, s (W (a j)) = W (b j)) {N : Type} [Fintype N]
    [DecidableEq N] (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω₁ (N → Ω₁))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω₁)).mulVec u) {q : ℕ}
    (e : Fin q → N → Ω₁) (w297300 : Fin q → N) (w654133 : ∀ t, e t ∈ V)
    (w755944 : ∀ t t', e t (w297300 t') = if t = t' then 1 else 0) (w477261 : ∀ v ∈ V, v = ∑ t, v (w297300 t) • e t)
    (hquot : ∀ t i, ∃ A B : MvPolynomial κ ℤ, v992012 (G^[20] m) A ∧ v992012 (G^[20] m) B ∧
      aeval (W ∘ a) B ≠ 0 ∧ aeval (W ∘ a) B * e t i = aeval (W ∘ a) A)
    (w399585 : Fin (S.r + 1) → ι) (w754155 : S.G.v294081 Ω₁) (w982001 : w754155.v753664 fun l => W (w399585 l)) {o : Fin (S.r + 1)}
    (w009972 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.v294081 Ω₁) (w686030 : Q₀.v753664 w009972) (w452745 : S.ω.w402805 o w009972)
    (H : AddSubgroup (S.G.v294081 S.E)) (w850282 : S.w213036 (w754155 - Q₀) = H) (T₀ : Finset (Fin (S.r + 1)))
    (w128787 : AlgebraicIndependent ℚ fun t : T₀ => W (w399585 t)) {g : ℕ} (hgm : g ≤ m)
    (w280994 : ∀ l, w854558 g (fun t : T₀ => W (w399585 t)) (w009972 l))
    (w348185 : ∀ l, IsAlgebraic (gen fun w109547 : Fin q × N => e w109547.1 w109547.2) (w009972 l)) (x : S.G.v294081 S.E)
    (hx : x.v753664 fun l => w698149 (w399585 l)) :
    ∃ (w157937 : S.G.v294081 S.E) (M : ℕ), x - w157937 ∈ H ∧ M ≠ 0 ∧
      M ∣ (G (Fintype.card N)).factorial * (G^[30] m).factorial ∧ (S.v089970 σ ^ M) w157937 = w157937 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have w890316 : v074912.v801307 G := hT.1.2.1
  set y : T' → Ω₁ := fun t => W t
  let w333906 := A
  choose A B w914168 w287275 hB0 hAB using hquot
  set Z : Fin q × N → Ω₁ := fun w109547 => e w109547.1 w109547.2
  have w784681 : ∀ w109547, w854558 (G^[21] m) y (Z w109547) := by
    intro w109547
    have h := w192698.w872400 w890316 hind (W ∘ a) (fun j => w244170 (hG.w016201 20 m) (hsize (a j)))
      (w914168 w109547.1 w109547.2) (w287275 w109547.1 w109547.2) (hB0 w109547.1 w109547.2)
    have he : Z w109547 = aeval (W ∘ a) (A w109547.1 w109547.2) / aeval (W ∘ a) (B w109547.1 w109547.2) :=
      eq_div_of_mul_eq (hB0 w109547.1 w109547.2) (by rw [mul_comm]; exact hAB w109547.1 w109547.2)
    rw [Function.iterate_succ_apply', he]
    exact h
  have w582784 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T').trans hcard
  have w069383 : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by rw [Fintype.card_fin]; exact hr)
  have w228374 : ∀ l, w854558 (G^[21] m) y (w009972 l) := by
    intro l
    have h := w557708 hG hT y hind (fun t : T₀ => W (w399585 t)) w128787 (m := 2 * m) (by omega)
      (fun t => w244170 (by omega) (hsize (w399585 t))) (w009972 l) (w280994 l)
    refine w244170 ?_ h
    have h2 : 2 * m ≤ G^[1] m := by
      have h1 : m + m ≤ G^[1] m := hG.v707039 (i := 0) (b := m) le_rfl le_rfl
      omega
    exact (hG.w907279 4 h2).trans (hG.w324033 (by norm_num) le_rfl)
  obtain ⟨t, htcard, w257393⟩ := w869576 y Z fun w109547 =>
    w301977.w592472 (E := ℚ) hind (w784681 w109547)
  have w140021 : Fintype.card t + Fintype.card T' + 1 ≤ G^[21] m := by
    have h1 : m + 1 ≤ G^[1] m := hG.v269580 m
    have h2 : m + 1 + (m + 1) ≤ G^[2] m := hG.v707039 h1 h1
    have h3 : G^[2] m ≤ G^[21] m := hG.w324033 (by norm_num) le_rfl
    rw [Fintype.card_coe]
    omega
  choose R hR1 w914978 hRb w972007 w426839 using fun l => w717535 hT (κ := t) y hind (G^[21] m) w140021
    (fun s : t => Z s) (fun s => w784681 s) (w009972 l) (w228374 l) (w257393 (w009972 l) (w348185 l))
  have w755456 : ∀ p : MvPolynomial κ ℤ, aeval (w698149 ∘ b) p = σ (aeval (w698149 ∘ a) p) := fun p => by
    rw [w104209 σ]
    exact congrArg (fun v => aeval v p) (funext hab)
  have hWs : ∀ p : MvPolynomial κ ℤ, aeval (W ∘ b) p = s (aeval (W ∘ a) p) := fun p => by
    rw [w104209 s]
    exact congrArg (fun v => aeval v p) (funext fun j => (hs j).symm)
  have w674354 : ∀ t i, aeval (w698149 ∘ a) (B t i) ≠ 0 := fun t i => by
    rw [← aeval_rename]
    exact w132038 _ (((w287275 t i).rename a).mono (hG.w324033 (by norm_num) le_rfl))
      (by rw [aeval_rename]; exact hB0 t i)
  let a' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun w109547 => rename a (A w109547.1 w109547.2)) fun w109547 => rename b (A w109547.1 w109547.2)
  let b' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun w109547 => rename a (B w109547.1 w109547.2)) fun w109547 => rename b (B w109547.1 w109547.2)
  let w : (Fin q × N) ⊕ (Fin q × N) → Ω₁ := Sum.elim Z fun w109547 => s (Z w109547)
  have hb : ∀ j, aeval w698149 (b' j) ≠ 0 := by
    rintro (w109547 | w109547)
    · change aeval w698149 (rename a _) ≠ 0
      rw [aeval_rename]
      exact w674354 _ _
    · change aeval w698149 (rename b _) ≠ 0
      rw [aeval_rename, w755456]
      exact (map_ne_zero σ).2 (w674354 _ _)
  have hw : ∀ j, aeval W (b' j) * w j = aeval W (a' j) := by
    rintro (w109547 | w109547)
    · change aeval W (rename a _) * e w109547.1 w109547.2 = aeval W (rename a _)
      rw [aeval_rename, aeval_rename]
      exact hAB _ _
    · change aeval W (rename b _) * s (e w109547.1 w109547.2) = aeval W (rename b _)
      rw [aeval_rename, aeval_rename, hWs, hWs, ← map_mul, hAB]
  let f : t → (Fin q × N) ⊕ (Fin q × N) := fun s => Sum.inl (s : Fin q × N)
  have hf : Function.Injective f := fun s s' h => Subtype.ext (Sum.inl_injective h)
  let R' : Fin (S.r + 1) → Polynomial (MvPolynomial ((Fin q × N) ⊕ (Fin q × N)) ℤ) :=
    fun l => (R l).map (rename f).toRingHom
  have w106403 : ∀ l, (R' l).leadingCoeff = rename f (R l).leadingCoeff := fun l =>
    Polynomial.leadingCoeff_map_of_injective (rename_injective f hf) _
  have hMb : G (G^[20] m + G (G^[21] m) + Fintype.card t) ≤ G^[50] m := by
    have w810077 : G (G^[21] m) = G^[22] m := (Function.iterate_succ_apply' G 21 m).symm
    have w739633 : G^[20] m ≤ G^[22] m := hG.w324033 (by norm_num) le_rfl
    have hc : Fintype.card t ≤ G^[23] m := by
      rw [Fintype.card_coe]
      exact htcard.trans (w582784.trans (hG.w016201 23 m))
    have h1 : G^[20] m + G (G^[21] m) ≤ G^[23] m := by
      rw [w810077]
      exact hG.v707039 w739633 le_rfl
    have h2 : G^[20] m + G (G^[21] m) + Fintype.card t ≤ G^[24] m := hG.v707039 h1 hc
    exact (hG.v073861 h2).trans (hG.w324033 (by norm_num) le_rfl)
  have w727681 : ∀ l, aeval (fun s : t => aeval w698149 (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
      aeval w698149 (rename a (B (s : Fin q × N).1 (s : Fin q × N).2))) (R l).leadingCoeff ≠ 0 := fun l =>
    w842550.w707602 hG hMb W w698149 w132038 _ _
      (fun s => ⟨(w914168 _ _).rename a, (w287275 _ _).rename a⟩) (fun s : t => Z s)
      (fun s => by rw [aeval_rename]; exact hB0 _ _)
      (fun s => by rw [aeval_rename, aeval_rename]; exact hAB _ _) _ (hRb l _) (w426839 l)
  have hlead : ∀ l, aeval (fun j => aeval w698149 (a' j) / aeval w698149 (b' j)) (R' l).leadingCoeff ≠ 0 := fun l => by
    rw [w106403, aeval_rename]
    exact w727681 l
  have hR' : ∀ l, (R' l).eval₂ (aeval w).toRingHom (w009972 l) = 0 := fun l => by
    rw [w307077]
    exact w972007 l
  obtain ⟨A', φ, w712313, w056385, w355243, w514009, hφw, w078812⟩ :=
    w842550.w869573 (E := S.E) W w698149 hspec a' b' w hb hw w009972 R' hR' hlead
  have w891304 : ∀ z : S.E, ∃ j : ℕ, j ≠ 0 ∧ (σ.toRingEquiv ^ j) z = z := fun z => by
    obtain ⟨j, hj, w261566⟩ := w320174.w053317 σ z
    exact ⟨j, hj, by rw [w320174.w539989]; exact w261566⟩
  have w107972 : ∀ w109547, φ ⟨Z w109547, w056385 (Sum.inl w109547)⟩ =
      aeval (w698149 ∘ a) (A w109547.1 w109547.2) / aeval (w698149 ∘ a) (B w109547.1 w109547.2) := fun w109547 => by
    rw [← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inl w109547)
  have w202965 : ∀ w109547, φ ⟨s (Z w109547), w056385 (Sum.inr w109547)⟩ = σ (φ ⟨Z w109547, w056385 (Sum.inl w109547)⟩) := fun w109547 => by
    rw [w107972, map_div₀, ← w755456, ← w755456, ← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inr w109547)
  have hfix : ∀ w109547, (σ.toRingEquiv ^ (G (Fintype.card N)).factorial) (φ ⟨Z w109547, w056385 (Sum.inl w109547)⟩) =
      φ ⟨Z w109547, w056385 (Sum.inl w109547)⟩ := fun w109547 => by
    exact w883700 w147258 σ.toRingEquiv w891304 s w333906 hA V hV (A'.restrictScalars ℚ) (φ.restrictScalars ℚ) e w297300
      w654133 w755944 w477261 (fun t i => w056385 (Sum.inl (t, i))) (fun t i => w056385 (Sum.inr (t, i))) (fun t i => w202965 (t, i))
      w109547.1 w109547.2
  set J := (G (Fintype.card N)).factorial
  set F := (G^[30] m).factorial with hF
  let c : t → S.E := fun s => φ ⟨Z s, w056385 (Sum.inl s)⟩
  have w726785 : ∀ l, (σ.toRingEquiv ^ (J * F)) (φ ⟨w009972 l, w355243 l⟩) = φ ⟨w009972 l, w355243 l⟩ := by
    intro l
    set w287700 := (R l).map (aeval c).toRingHom with w428503
    have hlc : (aeval c) (R l).leadingCoeff ≠ 0 := by
      have hc : c = fun s : t => aeval w698149 (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
          aeval w698149 (rename a (B (s : Fin q × N).1 (s : Fin q × N).2)) := funext fun s => hφw (Sum.inl s)
      rw [hc]
      exact w727681 l
    have w631584 : w287700 ≠ 0 := fun h => hlc (by
      have h' : w287700.coeff (R l).natDegree = (aeval c) (R l).leadingCoeff := Polynomial.coeff_map _ _
      rw [← h', h, Polynomial.coeff_zero])
    have w432456 : w287700.IsRoot (φ ⟨w009972 l, w355243 l⟩) := by
      have h := w078812 l
      rw [w307077] at h
      rw [Polynomial.IsRoot, w428503, Polynomial.eval_map]
      exact h
    have w639332 : ∀ k, (σ.toRingEquiv ^ J) (w287700.coeff k) = w287700.coeff k := fun k => by
      rw [w428503, Polynomial.coeff_map]
      change (σ.toRingEquiv ^ J) (aeval c _) = aeval c _
      rw [w104209]
      exact congrArg (fun v => aeval v ((R l).coeff k)) (funext fun s => hfix s)
    have h := w074905 (σ.toRingEquiv ^ J) w287700 w631584 w639332 w432456
    have hd : w287700.natDegree ≤ G^[30] m := by
      refine Polynomial.natDegree_map_le.trans ((w914978 l).trans ?_)
      exact (hG.v073861 (le_refl (G^[21] m))).trans (hG.w324033 (by norm_num) le_rfl)
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hd
    rw [pow_mul, hF, hc', pow_mul]
    exact w786900 _ h c'
  let ξ : Fin (S.r + 1) → S.E := fun l => φ ⟨w009972 l, w355243 l⟩
  have hξ : S.ω.w402805 o ξ := w137312 S w452745 (w825370 A' φ w009972 w355243)
  obtain ⟨w157937, w419631⟩ : ∃ P : S.G.v294081 S.E, P.v753664 ξ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous hξ.2.2
    ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hact : (S.v089970 σ ^ (J * F)) w157937 = w157937 := by
    rw [w000423]
    have h := w640684 S (σ ^ (J * F)) w419631
    have w780738 : (fun l => (σ ^ (J * F)) (ξ l)) = ξ := funext fun l => by
      have h' := w726785 l
      rw [w320174.w539989] at h'
      rw [AlgEquiv.coe_pow]
      exact h'
    rw [w780738] at h
    exact w473788.v294081.v753664.ext h w419631
  obtain ⟨w716763, w605446, -⟩ := w192698.w255103 S (K := Ω₁) (L := S.E) A'.val Subtype.val_injective φ
  have h1 : (w754155, x) ∈ w716763 := by
    refine (w605446 _ _).2 ⟨fun l => ⟨W (w399585 l), w712313 (w399585 l)⟩, w982001, ?_⟩
    have hXs : (fun l => φ ⟨W (w399585 l), w712313 (w399585 l)⟩) = fun l => w698149 (w399585 l) := funext fun l => w514009 _
    rw [hXs]
    exact hx
  have h2 : (Q₀, w157937) ∈ w716763 := (w605446 _ _).2 ⟨fun l => ⟨w009972 l, w355243 l⟩, w686030, w419631⟩
  have h3 : (w754155 - Q₀, x - w157937) ∈ w716763 := w716763.sub_mem h1 h2
  obtain ⟨z, w922698, hz2⟩ := (w605446 _ _).1 h3
  have w217862 := w473788.v294081.w068481 (E := S.E) A'.val Subtype.val_injective φ z w922698 hz2
  have hmem : x - w157937 ∈ H := by
    rw [← SetLike.mem_coe, ← w850282]
    exact w217862
  exact ⟨w157937, J * F, hmem, Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), dvd_rfl, hact⟩


end w387988.w430892.w642734
