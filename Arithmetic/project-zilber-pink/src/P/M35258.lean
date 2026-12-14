import Mathlib
import P.M94563
import P.M32206
import P.M08250
import P.M56821

set_option autoImplicit false

namespace w299695.w933413

open w160848.K w160848.K.w273655 w160848.K.w852649 w160848.K.w766571 w160848.K.w615339 w160848.K.w801682 Set Module Function
open w920401 (w523590 W pull v592540 w943200 w451596 v887503)

variable {I κ : Type} {n d : ℕ} {L : List (w523590 I)}

theorem w455722 {e : Fin n × I ↪ κ} {f : w523590 κ} : f ∈ w073250 e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [w073250]

theorem w674448 (e : Fin n × I ↪ κ) (i : Fin n) {f : w523590 I} (h : f ∈ W L ^ d) :
    w704041 (w764856 (w073250 e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  w185978 (C := w764856 L) (D := w764856 (w073250 e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (w455722.2 ⟨i, _, u, rfl⟩)]) (w254490 d f h)

theorem w712775 {L' : List (w523590 I)} (h : ∀ u ∈ L, u ∈ L') {f : w523590 I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  w111675 (w732845 (C := w764856 L) (C' := w764856 L') subset_rfl (union_subset_union_right _ h) (w254490 d f hf))

theorem w630144 {f : w929030 I} : w476770 L d f ↔ w858669 (w764856 L) d f :=
  ⟨fun h => (w141333 d f).2 ⟨w254490 d _ h.1, w254490 d _ h.2⟩,
    fun h => ((w141333 d f).1 h).imp w111675 w111675⟩

theorem w927881 (e : Fin n × I ↪ κ) (i : Fin n) {f : w929030 I} (h : w476770 L d f) :
    w858669 (w764856 (w073250 e L)) d fun x => f (x ∘ fun j => e (i, j)) := (w141333 d _).2 ⟨w674448 e i h.1, w674448 e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem w220256 (L : List (w523590 κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : w704041 (w764856 L) 1 l :=
  w288885 (C := w764856 L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem w145270 {L : List (w523590 κ)} (h : ∀ f ∈ L, w943200 f) : v374654 (w764856 L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem w840038 (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, w943200 f) : ∀ f ∈ w073250 e L, w943200 f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := w455722.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem w252626 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem w396842 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem w419430 (e : Fin n × I ↪ κ) (h : w451596 d L) : w451596 d (w073250 e L) := fun f hf =>
  ⟨w840038 e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := w455722.1 hf
    exact w111675 (.congr (fun x _ => (w252626 ((h g hg).1 1) _ x _).trans (w396842 _ _))
      (w132791 Finset.univ fun k => w938940 (w674448 e i ((h g hg).2 k)) _))⟩

theorem w592148 (h : w451596 d L) (h2 : 2 ≤ d) : w759782 (w764856 L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨w145270 fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => w396842 _ e) (w132791 Finset.univ fun k => w938940 (w254490 d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (w709961 (Y := I → ℝ) h2).w749805
    obtain ⟨f, u, v⟩ := w691503 (C := w764856 L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, w220256 L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem w163028 {L : List (w523590 κ)} (hL : v374654 (w764856 L)) {H : κ → w523590 κ} (h : ∀ i, w704041 (w764856 L) d (H i)) (p : κ → ℝ) :
    w920401.w799124 H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => w577280 hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem w210433 {c b S : ℕ} (h : w548221 L c b) (hL : ∀ f ∈ L, w943200 f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    w763517 (w764856 (w073250 e L)) fun M => w920401.w731930 c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have w942729 := w145270 (w840038 (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine w850934 φ 1 M _ w942729 (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z w512847 => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := w455722.1 u
      exact ⟨_, .gen (Or.inr (w455722.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, w220256 _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (w512847 z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => w111675 ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(w512847 p hp).2.1, map_zero]; rfl, (w163028 w942729 pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (w512847 p hp).2.2.1

theorem w301140 {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : w920401.w731930 a x ≤ w920401.w731930 b y := (w920401.A.w356135.2.2 a b x y).2.1 h h'
theorem w466836 (a b x : ℕ) : w920401.w731930 a (w920401.w731930 b x) = w920401.w731930 (a + b) x := (w920401.A.w356135.2.2 a b x x).1
theorem w182631 {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (w920401.A.w356135.2.2 0 0 x x).2.2 h

theorem w001675 : w275897 := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := w182631 (hb.trans h1)
  have c : ∀ T : List (Fin n), v887503 b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((w920401.A.w356135.1 κ _ b 0).2.2.2.2.2.2.1
        (((w920401.A.w356135.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (w073250 e L).length ≤ S * S := by simpa [w073250] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (w920401.v527048.w067306.1 κ (2 ^ S) (w073250 e L) H P ⟨by omega, by omega, ((w920401.A.w356135.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => w555204 _ (by omega) (hH i)) hP).trans_eq (w466836 3 1 S)

theorem w305216 : w447711 := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ w073250 e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [w455722]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (w419430 e hL f ((he f).1 hf)).imp_right fun u j =>
    w555204 _ h1 (w712775 (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => w712775 (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, w455722]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem w716869 (l : ℂ →L[ℝ] ℝ) {f : w929030 I} (h : w818587 f) (j : I) : v592540 j (fun x => l (f x)) = fun x => l (w485600 j f x) :=
  funext fun x => by
    rw [v592540, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem w638166 : w844193 := by
  intro I _ _ L D D' f f'
  have w220534 : ∀ (d : ℕ) (z : ℂ), w476770 L d fun _ => z := fun d z => w630144.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, w476770 L d g → d ≤ d' → w476770 L d' g := fun h u => h.imp (w555204 L u) (w555204 L u)
  have add : ∀ {d g g'}, w476770 L d g → w476770 L d g' → w476770 L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, w476770 L d g → w476770 L d' g' → w476770 L (d + d') (g * g') := fun h u =>
    w630144.2 ((w182767 _ _).2.2.2.2.2.2 _ _ _ _ (w630144.1 h) (w630144.1 u))
  refine ⟨w220534 D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (w712775 u) (w712775 u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((w920401.A.w356135.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : w818587 f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨w716869 Complex.reCLM s j ▸ (a _ h.1).2 j, w716869 Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have w857491 : ∀ a k, w476770 L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact w220534 _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), w476770 L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact w220534 _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (w857491 a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (w220534 _ 0) fun m hm => mono (mul (w220534 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (w523590 I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨w111675 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    w111675 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => w712775 sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (w716869 Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (w716869 Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end w299695.w933413
