module

public import P.M12791
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w439130.V.w618655 w439130.V.w564828.v786994
open Fintype (card)

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simp [MvPolynomial.support_X]
    exact Nat.one_le_two_pow

private theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g ≤ G' g ∧ G g ≤ G' g ∧ G (G g) ≤ G' g :=
  ⟨(hG.1.w016201 99 g).trans (hG.2 g),
    (hG.1.w324033 (i := 1) (by norm_num) le_rfl).trans (hG.2 g),
    (hG.1.w324033 (i := 2) (by norm_num) le_rfl).trans (hG.2 g)⟩

private theorem w268920 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

variable (X : w289150)

private abbrev w328027 (g : ℕ) (hS : X.v074912 g) : w198150 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }

private theorem w209247 (hV : w306177) (d : Derivation ℚ X.K X.K)
    (hκ : ∀ x ∈ X.κ, d x = 0) (hT : ∀ i, d (X.T i) = 0) : d = 0 := by
  rw [hV X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ d hκ]
  simp [hT]

private theorem w187722 (w : Fin X.s → X.K) : ∀ x ∈ X.κ, (∑ j, w j • X.D j) x = 0 := by
  intro x hx
  rw [w268920]
  simp [X.vertical _ x hx]

private theorem w142878 (w : Fin X.s → X.K) (i : Fin X.s) : (∑ j, w j • X.D j) (X.T i) = w i := by
  rw [w268920]
  simp [X.dual]

private theorem v821012 (hV : w306177) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (w573381 : LinearIndependent X.K v) (c : κ → X.K)
    (hc : ∀ i, ∑ a, c a * v a (X.T i) = 0) : c = 0 := by
  have h0 : ∑ a, c a • v a = 0 := w209247 X hV _
    (fun x hx => by rw [w268920]; simp [hκ _ x hx]) (fun i => by rw [w268920]; exact hc i)
  funext a
  exact Fintype.linearIndependent_iff.1 w573381 c h0 a

private theorem v728609 (hV : w306177) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (w573381 : LinearIndependent X.K v) : card κ ≤ X.s := by
  let L : Derivation ℚ X.K X.K →ₗ[X.K] (Fin X.s → X.K) :=
    { toFun := fun d i => d (X.T i)
      map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent X.K (L ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := v821012 X hV v hκ w573381 c (fun i => by
      have := congrFun hc i
      simpa [L, Finset.sum_apply] using this)
    exact fun a => congrFun h a
  simpa using hL.fintype_card_le_finrank

private theorem w081309 {G : ℕ → ℕ} (hL : v074912.v602443 G) {g : ℕ} (hS : X.v074912 g) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w559697 : X.w026923 g v) (a : κ) (f : X.K) (hf : w854558 g X.y f) :
    w854558 (G g) X.y (v a f) := by
  have hS' : w439130.V.w618655.Field.v686540 g X.tov386368 X.y X.c X.w := hS
  have hcard := hS'.card_le
  have h1 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  refine hL.2.2.2.2.2.2.2.1 (w328027 X g hS) g (v a) f ⟨h1, h1, ?_⟩ hf
  rintro (k | i)
  · have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS'.base]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    show w854558 g X.y (v a (X.c (X.j k)))
    rw [w559697.1 a _ hmem]
    have : 0 < card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    exact w568469 _ (by omega)
  · exact w559697.2.2 a i

private theorem w603147 {G : ℕ → ℕ} (hV : w306177) (hC : v074912.w199437 G) {g : ℕ} (hS : X.v074912 g)
    {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K) (w559697 : X.w026923 g v) (c : κ → X.K)
    (hc : ∀ i, w854558 g X.y ((∑ a, c a • v a) (X.T i))) (a : κ) : w854558 (G g) X.y (c a) := by
  have hS' : w439130.V.w618655.Field.v686540 g X.tov386368 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  have hle : card κ ≤ g := (v728609 X hV v w559697.1 w559697.2.1).trans hsg
  obtain ⟨c', hc', heq⟩ := hC (w328027 X g hS) g ⊤ (Fin X.s) κ (fun i a => v a (X.T i))
    (fun i => (∑ a, c a • v a) (X.T i)) hle
    (fun i => ⟨⟨IntermediateField.mem_top, hc i⟩, fun a => ⟨IntermediateField.mem_top, w559697.2.2 a i⟩⟩)
    ⟨c, fun i => by rw [w268920]; simp only [mul_comm]⟩
  have h : c - c' = 0 := v821012 X hV v w559697.1 w559697.2.1 _ (fun i => by
    have h := heq i
    rw [w268920] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm])
  rw [sub_eq_zero.1 h]
  exact (hc' a).2

private theorem w149480 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ F : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ F, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ F, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun F => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ F, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have w887421 : P F := (Finset.mem_filter.1 hF).2
  refine ⟨F, w887421, fun x hx h0 => ?_⟩
  by_contra w713276
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (funext h)
  have w966920 : i ∉ F := fun h => hi (h0 i h)
  have hPi : P (insert i F) := by
    intro t
    obtain ⟨w, hw, w631577⟩ := w887421 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [w631577 f hf, h0 f hf]
  have := hmax (insert i F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem w966920] at this
  omega

private theorem v300086 {G G' : ℕ → ℕ} (hV : w306177) (hG : Lift G G') (hL : v074912.v602443 G)
    (hC : v074912.w199437 G) {g : ℕ} (hS : X.v074912 g) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (w559697 : X.w026923 g v) (μ : Type) (A : μ → Fin X.s → X.K) (hA : ∀ m i, w854558 g X.y (A m i))
    (w057364 : ∀ m a, ∑ i, A m i * v a (X.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.w026923 (G' g) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ X.K X.K, d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔
        (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0 := by
  classical
  have hS' : w439130.V.w618655.Field.v686540 g X.tov386368 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  obtain ⟨w417284, w688451, w626430⟩ := w499395 hG g
  have w839725 : g ≤ G g := (hG.1.v269580 g).le
  obtain ⟨F, hsurj, hinj⟩ := w149480 A
  have hw : ∀ f : F, ∃ w : Fin X.s → X.K, (∀ j, w854558 (G (G g)) X.y (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : F, w f' = if f' = f then 1 else 0 := by
    intro f
    have hT := hS'.size.2.2 (f : Fin X.s)
    have hint := (hL.1 (w328027 X g hS) g _ _ hT hT).2.2.2.2.2
    have h0 : w854558 (G g) X.y (0 : X.K) := by simpa using hint 0 (by simp)
    have h1 : w854558 (G g) X.y (1 : X.K) := by simpa using hint 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin X.s) then 1 else 0)
    obtain ⟨c, hc, w215363⟩ := hC (w328027 X g hS) (G g) ⊤ (μ ⊕ F) (Fin X.s)
      (Sum.elim A fun f' i => if i = (f' : Fin X.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by simp only [Fintype.card_fin]; omega)
      (by
        rintro (m | f')
        · exact ⟨⟨IntermediateField.mem_top, h0⟩,
            fun j => ⟨IntermediateField.mem_top, w968506 w839725 (hA m j)⟩⟩
        · refine ⟨⟨IntermediateField.mem_top, ?_⟩, fun j => ⟨IntermediateField.mem_top, ?_⟩⟩ <;>
            dsimp only [Sum.elim_inr] <;> split_ifs <;> assumption)
      ⟨x, by
        rintro (m | f')
        · simpa using hx m
        · simp [hxF _ f'.2]⟩
    exact ⟨c, fun j => (hc j).2, fun m => by simpa using w215363 (.inl m),
      fun f' => by simpa using w215363 (.inr f')⟩
  choose w w711671 w293587 w631577 using hw
  let U : F → Derivation ℚ X.K X.K := fun f => ∑ j, w f j • X.D j
  have w059787 : ∀ f, ∀ x ∈ X.κ, U f x = 0 := fun f => w187722 X (w f)
  have hUT : ∀ f i, U f (X.T i) = w f i := fun f => w142878 X (w f)
  let Q : Submodule X.K (Derivation ℚ X.K X.K) :=
    { carrier := {d | (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0}
      add_mem' := by
        rintro d e ⟨w110546, w469865⟩ ⟨he1, w441559⟩
        refine ⟨fun x hx => by simp [w110546 x hx, he1 x hx], fun m => ?_⟩
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, w469865 m, w441559 m, add_zero]
      zero_mem' := ⟨fun x _ => by simp, fun m => by simp⟩
      smul_mem' := by
        rintro c d ⟨w110546, w469865⟩
        refine ⟨fun x hx => by simp [w110546 x hx], fun m => ?_⟩
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, w469865 m, mul_zero] }
  let t₀ : Set (Derivation ℚ X.K X.K) := Set.range v ∪ Set.range U
  have w719919 : t₀ ⊆ Q := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨w559697.1 a, fun m => w057364 m a⟩
    · exact ⟨w059787 f, fun m => by simp only [hUT]; exact w293587 f m⟩
  have w553802 : ∀ d ∈ t₀, ∀ i, w854558 (G' g) X.y (d (X.T i)) := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩) i
    · exact w968506 w417284 (w559697.2.2 a i)
    · rw [hUT]
      exact w968506 w626430 (w711671 f i)
  have w422795 : Function.Injective v := w559697.2.1.injective
  obtain ⟨b, hbt, w718680, w802162, hb⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff w422795).2 w559697.2.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hbt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ X.K X.K := fun k => (e k : Derivation ℚ X.K X.K)
  have hu : ∀ k, u k ∈ b \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have w991442 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = b := by
    rw [Set.Sum.elim_range]
    have : Set.range u = b \ Set.range v := by
      ext d
      constructor
      · rintro ⟨k, rfl⟩
        exact hu k
      · intro hd
        exact ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩
    rw [this, Set.union_sdiff_cancel w718680]
  have w376249 : Function.Injective (Sum.elim v u) :=
    w422795.sumElim w991442 (fun a k h => (hu k).2 ⟨a, h⟩)
  have hli : LinearIndependent X.K (Sum.elim v u) := (linearIndepOn_id_range_iff w376249).1 (by rw [hrange]; exact hb)
  have w477261 : Submodule.span X.K (Set.range (Sum.elim v u)) = Submodule.span X.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 w802162)
  have hmem : ∀ a, Sum.elim v u a ∈ t₀ := fun a => hbt (hrange.subset (Set.mem_range_self a))
  refine ⟨_, u, ⟨fun a x hx => (w719919 (hmem a)).1 x hx, hli, fun a i => w553802 _ (hmem a) i⟩, fun d => ?_⟩
  rw [w477261]
  constructor
  · intro hd
    exact Submodule.span_le.2 w719919 hd
  · rintro ⟨w110546, w469865⟩
    have w354342 : d = ∑ f : F, d (X.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : F, d (X.T f) • U f) (X.T i)) (fun m => ?_) (fun f hf => ?_)
      · refine w209247 X hV _ (fun x hx => ?_) (fun i => congrFun hy i)
        simp [w110546 x hx, w059787 _ x hx]
      · simp only [Derivation.sub_apply, w268920, hUT, mul_sub, Finset.sum_sub_distrib, w469865 m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, w293587 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : F => w631577 f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [w354342]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

theorem w417410 : w552939 := by
  intro hV G G' hG hL hC X g κ _ v hS w559697
  exact ⟨v728609 X hV v w559697.1 w559697.2.1,
    fun a f hf => w968506 (w499395 hG g).2.1 (w081309 X hL hS v w559697 a f hf),
    fun c hc a => w968506 (w499395 hG g).2.1 (w603147 X hV hC hS v w559697 c hc a),
    fun μ A hA w057364 => v300086 X hV hG hL hC hS v w559697 μ A hA w057364⟩

end w439130.V.w214750.v131027
