module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial Module
open Fintype (card)

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

private lemma w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (w424165 hG) hij b).trans (hG.1.iterate j hb)

private lemma w628012 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 1) * (b + 2) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc (b + 1) * (b + 2) ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma v456806 {G : ℕ → ℕ} (hG : w767388 G) {a b d M : ℕ} (ha : a ≤ b * M) (hb : b ≤ M)
    (hd : d ≤ M) : a + b + b + d + 2 ≤ G M := by
  have := w628012 hG M
  have : b * M ≤ M * M := Nat.mul_le_mul_right _ hb
  nlinarith

private lemma w119924 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    w693344 d u = w850248.w965591 d u :=
  (Matrix.det_transpose _).symm

private lemma w258120 {K ι ι' : Type} [Field K] [CharZero K] {x : ι → K}
    {t : ι' → K} (h : IsTranscendenceBasis ℚ (Sum.elim x t)) : IsTranscendenceBasis (gen x) t := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hswap : Sum.elim x t ∘ Sum.swap = Sum.elim t x := by ext (_ | _) <;> rfl
  have hind : AlgebraicIndependent ℚ (Sum.elim t x) :=
    hswap ▸ h.1.comp _ Sum.swap_leftInverse.injective
  refine (AlgebraicIndependent.sumElim_iff.mp hind).2.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have := h.isAlgebraic
  rw [show Algebra.adjoin ℚ (Set.range (Sum.elim x t)) =
    (Algebra.adjoin (Algebra.adjoin ℚ (Set.range x)) (Set.range t)).restrictScalars ℚ by
      rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin]] at this
  exact this

private lemma w848400 {K ι : Type} [Field K] [CharZero K] [Finite ι]
    (L : IntermediateField ℚ K) (v : ι → K) (w573381 : gen v = ⊤) :
    (⊤ : IntermediateField L K).FG := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x ∈ gen v := w573381 ▸ IntermediateField.mem_top
  have hle : gen v ≤
      (IntermediateField.adjoin L (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      IntermediateField.subset_adjoin L _ (by simp [← hi])
  exact hle hx

private lemma w647492 (ext : w850248.w469660) (X : v386368)
    (E : Derivation ℚ X.K X.K) (hE : w850248.w186033 X.κ E) :
    E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section Point
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private lemma w557432 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma v939105 {x x' : K} (hx : x ∈ z.A) (hx' : x' ∈ z.A) :
    z.val (x * x') = z.val x * z.val x' := by
  rw [w557432 z hx, w557432 z hx', w557432 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

private lemma v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]
  exact map_one z.φ

private lemma v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

private lemma v731530 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ * z.val x = 1 := by
  rw [← v939105 z hx' hx, inv_mul_cancel₀ h0, v511997]

private lemma w109958 {β : Type} [Finite β] (v : AbsoluteValue F ℝ) (M : β → K)
    (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0) :
    ∃ b₀, M b₀ ≠ 0 ∧ z.val (M b₀) ≠ 0 ∧ ∀ b, v (z.val (M b / M b₀)) ≤ 1 := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => M b ≠ 0)
    (fun b => v (z.val (M b))) ⟨b₁, by simpa using h₁⟩
  have h₀ : M b₀ ≠ 0 := (Finset.mem_filter.mp hb₀).2
  have hinv := v731530 z (hM b₀).1 (hM b₀).2 h₀
  have w573381 : z.val (M b₀) ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  refine ⟨b₀, h₀, w573381, fun b => ?_⟩
  by_cases hb : M b = 0
  · simp [hb, v767216]
  rw [div_eq_mul_inv, v939105 z (hM b).1 (hM b₀).2, map_mul]
  have hle : v (z.val (M b)) ≤ v (z.val (M b₀)) := hmax b (by simpa using hb)
  have w313712 : v (z.val (M b₀)⁻¹) * v (z.val (M b₀)) = 1 := by rw [← map_mul, hinv, map_one]
  nlinarith [v.nonneg (z.val (M b₀)⁻¹)]

end Point

private lemma w265662 {G : ℕ → ℕ} (hR : w921464 G) (E : w198150) (g : ℕ)
    {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (ρ : E.K) (P : Prop)
    (hc : E.w889322 g c) (hy : E.w889322 g y) (hρ : w854558 g E.y ρ)
    (h : P → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ) :
    ∃ S : Finset E.K, w133511 (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F]
      (z : v294081 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
      (∀ i, w (z.val (y i)) ≤ 1) → P →
        w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  by_cases hP : P
  · obtain ⟨S, hS, hSc, hb⟩ := hR E g γ ι c y ρ hc hy hρ (h hP)
    exact ⟨S, hS, hSc, fun F _ z hS hy hρ w μ hμ hw hy' _ => hb F z hS hy hρ w μ hμ hw hy'⟩
  · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun _ _ _ _ _ _ _ _ _ _ _ hp => absurd hp hP⟩

private lemma w030674 {K F β : Type} [Field K] [Field F] [Finite β] (z : v294081 K F)
    (v : AbsoluteValue F ℝ) (N r : ℝ) (f : K) (M : β → K) (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A)
    (hf : f ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0)
    (w432456 : ∀ b₀, M b₀ ≠ 0 → (∀ b, v (z.val (M b / M b₀)) ≤ 1) →
      v (z.val (f / M b₀)) ≤ N * r ∧ (IsNonarchimedean v → v (z.val (f / M b₀)) ≤ r)) :
    ∃ b₀, z.val (M b₀) ≠ 0 ∧ v (z.val f) ≤ N * r * v (z.val (M b₀)) ∧
      (IsNonarchimedean v → v (z.val f) ≤ r * v (z.val (M b₀))) := by
  obtain ⟨b₀, h0, w961853, hle⟩ := w109958 z v M hM h₁
  obtain ⟨hb, hb'⟩ := w432456 b₀ h0 hle
  have hq : f / M b₀ ∈ z.A := by rw [div_eq_mul_inv]; exact z.A.mul_mem hf (hM b₀).2
  have w107972 : v (z.val f) = v (z.val (f / M b₀)) * v (z.val (M b₀)) := by
    rw [← map_mul, ← v939105 z hq (hM b₀).1, div_mul_cancel₀ _ h0]
  refine ⟨b₀, w961853, ?_, fun hna => ?_⟩
  · rw [w107972]; exact mul_le_mul_of_nonneg_right hb (v.nonneg _)
  · rw [w107972]; exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

private lemma w865084 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) (w188932 : w617428 G)
    {g : ℕ} {X : v386368} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (hX : v686540 g X y c w) {m : ℕ} (j : Fin m → γ)
    (hbasis : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) {x₀ : X.K} (hx₀ : w854558 g y x₀)
    (d : Derivation ℚ X.K X.K) (hc : ∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1)
    (w416322 : ∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) {x : X.K} (hx : w854558 g y x) :
    w854558 (G^[4] (2 * g)) y (d x / x) := by
  classical
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hg : ∀ i, g ≤ G^[i] (2 * g) := fun i =>
    (by omega : g ≤ 2 * g).trans (w496146 hG (Nat.zero_le i) le_rfl)
  have w254759 : ∀ v : X.K, v = 0 ∨ v = 1 → w854558 (G (2 * g)) y v := by
    have h₀ : w854558 (2 * g) y x₀ := w968506 (hg 0) hx₀
    have hq := (hS.1 E (2 * g) _ _ h₀ h₀).2.2.2.2.2
    rintro v (rfl | rfl)
    · simpa using hq 0 (by simp)
    · simpa using hq 1 (by simpa using Nat.one_le_two_pow)
  have w253186 : Function.Injective j := fun a b h =>
    Sum.inl_injective (hbasis.1.injective (by simp [h]))
  have hm : m ≤ card γ := by simpa using Fintype.card_le_of_injective j w253186
  have hsub : gen (c ∘ j) ≤ X.κ := hX.base ▸
    IntermediateField.adjoin.mono ℚ _ _ (Set.range_comp_subset_range j c)
  let X' : v386368 :=
    { K := X.K, κ := gen (c ∘ j), w775708 := ⟨Finset.univ.image (c ∘ j), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := w848400 _ _ hX.top, s := X.s, T := X.T,
      basis := w258120 hbasis, D := X.D,
      vertical := fun i x hx => X.vertical i x (hsub hx), dual := X.dual }
  have w247210 := hX.card_le
  have w974735 : ∀ {x : X.K}, w854558 g y x → w854558 (G (2 * g)) y x := fun h =>
    w968506 (hg 1) h
  have hX' : v686540 (G (2 * g)) X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hX.indep, base := rfl
      top := by
        rw [eq_top_iff, ← hX.top]
        exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have : 2 * g ≤ G^[1] (2 * g) := w424165 hG _
        simp only [Fintype.card_sum, Fintype.card_fin]
        change card τ + m + (card γ + card μ) + X.s ≤ G^[1] (2 * g)
        omega
      size := ⟨fun b => w974735 (hX.size.1 (j b)), fun l => by
        cases l with
        | inl b => exact w974735 (hX.size.1 b)
        | inr b => exact w974735 (hX.size.2.1 b), fun i => w974735 (hX.size.2.2 i)⟩ }
  have hd : w854558 (G^[2] (2 * g)) y (d x) :=
    w188932 (G (2 * g)) X' τ (Fin m) (γ ⊕ μ) y (c ∘ j) (Sum.elim c w) d hX'
      (fun b => w254759 _ (hc b)) (fun i => w254759 _ (w416322 i)) x (w974735 hx)
  have hi : w854558 (G^[3] (2 * g)) y x⁻¹ :=
    (hS.1 E (G^[2] (2 * g)) x x (w968506 (hg 2) hx) (w968506 (hg 2) hx)).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 E (G^[3] (2 * g)) _ _ (w968506 (w496146 hG (by norm_num) le_rfl)
    hd) hi).2.1

theorem w144541 : w003817 := by
  classical
  intro w209400 w145713 w874694 w251088 G G' hL hS w188932 hR g X τ γ μ _ _ _ y c w hX K₀ _ _ w800936 ι n w107538
    T₀ hT B _ u hcard hu w513829
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · exact ⟨1, ∅, ∅, ⟨by simp, by simp⟩, by simp, subset_rfl, fun F _ z _ =>
      ⟨by rw [v511997]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := w209400 X γ c hX.base K₀ w800936 ι n w107538 T₀ hT
  have hG := hL.1
  set w499190 : ℕ → ℕ := fun i => G^[i] (2 * g)
  have w865163 : ∀ i, G (w499190 i) = w499190 (i + 1) := fun i =>
    (Function.iterate_succ_apply' G i _).symm
  have w583910 : ∀ {i i'}, i ≤ i' → w499190 i ≤ w499190 i' := fun h => w496146 hG h le_rfl
  have two_le : 2 * g ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w020489 : w499190 0 = 2 * g := rfl
  have pow_le : (g + 2) ^ (g + 2) ≤ w499190 1 :=
    (hG.2 g).trans ((hG.1 (by omega : g ≤ 2 * g)).trans_eq (Function.iterate_one G ▸ rfl))
  have w912113 : ∀ i ≤ 98, w499190 i ≤ G' g := fun i hi =>
    calc w499190 i = G^[i] (2 * g) := rfl
      _ ≤ G^[i] (G g) := hG.1.iterate i two_le
      _ = G^[i + 1] g := (Function.iterate_succ_apply G i g).symm
      _ ≤ G^[99] g := w496146 hG (by omega) le_rfl
      _ ≤ G' g := hL.2 g
  have w247210 := hX.card_le
  have hs : X.s ≤ g := by omega
  have hng : n ≤ g := by omega
  have hgl : ∀ i, g ≤ w499190 i := fun i => (show g ≤ w499190 0 by omega).trans (w583910 (Nat.zero_le i))
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have w974735 : ∀ {i i' : ℕ} {x : X.K}, i ≤ i' → w854558 (w499190 i) y x → w854558 (w499190 i') y x :=
    fun h => w968506 (w583910 h)
  have hg : ∀ i {x : X.K}, w854558 g y x → w854558 (w499190 i) y x := fun i =>
    w968506 (hgl i)
  have hmul : ∀ i {x x' : X.K}, w854558 (w499190 i) y x → w854558 (w499190 i) y x' →
      w854558 (w499190 (i + 1)) y (x * x') := fun i {x x'} hx hx' => by
    rw [← w865163]; exact (hS.1 E (w499190 i) x x' hx hx').2.1
  have hinv : ∀ i {x : X.K}, w854558 (w499190 i) y x → w854558 (w499190 (i + 1)) y x⁻¹ :=
    fun i {x} hx => by rw [← w865163]; exact (hS.1 E (w499190 i) x x hx hx).2.2.2.1
  have w557112 : ∀ i {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K), card ι ≤ w499190 i →
      (∀ a b, w854558 (w499190 i) y (M a b)) → w854558 (w499190 (i + 1)) y M.det :=
    fun i ι _ _ M hc hM => by rw [← w865163]; exact (hS.2.1 E (w499190 i) ι).2 M hc hM
  have hdx : ∀ d : Derivation ℚ X.K X.K, (∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1) →
      (∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) → ∀ x, w854558 g y x →
        w854558 (w499190 4) y (d x / x) := fun d hc w416322 x hx =>
    w865084 hG hS w188932 hX j hbasis (w513829 a₀).2 d hc w416322 hx
  have w264725 : ∀ l : Fin k ⊕ Fin X.s,
      (∀ b, Sum.elim δ X.D l (c (j b)) = 0 ∨ Sum.elim δ X.D l (c (j b)) = 1) ∧
      ∀ i, Sum.elim δ X.D l (X.T i) = 0 ∨ Sum.elim δ X.D l (X.T i) = 1 := by
    rintro (a | i)
    · exact ⟨(hδ a).2.2, fun i => .inl ((hδ a).2.1 i)⟩
    · refine ⟨fun b => .inl (X.vertical i _ ?_), fun i' => ?_⟩
      · exact hX.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨j b, rfl⟩
      · simp only [Sum.elim_inr, X.dual]
        split_ifs <;> simp
  let ξ : B → Fin k ⊕ Fin X.s → X.K := fun a => ι ∘ u a ∘ e
  let full : B → X.K := fun a => w850248.w965591 (Sum.elim δ X.D) (ξ a)
  let β := Fin X.s → Fin k ⊕ Fin X.s
  let w399324 : B → β → X.K := fun a b => w850248.w965591 X.D (ξ a ∘ b)
  have w999132 : card (Fin k ⊕ Fin X.s) = n := by simpa using Fintype.card_congr e
  have w491845 : ∀ a, w854558 (w499190 5) y (full a) := fun a =>
    w557112 4 _ (by rw [w999132]; exact hng.trans (hgl 4))
      fun i l => hdx _ (w264725 l).1 (w264725 l).2 _ (hu a (e i))
  have w938225 : ∀ a b, w854558 (w499190 5) y (w399324 a b) := fun a b =>
    w557112 4 _ (by simpa using hs.trans (hgl 4))
      fun i l => hdx _ (w264725 (.inr l)).1 (w264725 (.inr l)).2 _ (hu a (e (b i)))
  have w452776 : ∀ a, ι (w693344 w107538 (u a)) ≠ 0 := fun a => (map_ne_zero ι).mpr (w513829 a).1
  have w865424 : ∀ a, full a = ψ * ι (w693344 w107538 (u a)) := fun a => by
    rw [w119924]; exact hcon (u a)
  have hψs : w854558 (w499190 6) y ψ := by
    have : ψ = full a₀ * (ι (w693344 w107538 (u a₀)))⁻¹ := by
      rw [w865424, mul_inv_cancel_right₀ (w452776 a₀)]
    rw [this]
    exact hmul 5 (w491845 a₀) (hinv 4 (hg 4 (w513829 a₀).2))
  have w366857 : w854558 (w499190 7) y ψ⁻¹ := hinv 6 hψs
  have hquot : ∀ {x x' : X.K}, w854558 (w499190 5) y x → w854558 (w499190 5) y x' →
      w854558 (w499190 7) y (x / x') := fun hx hx' => by
    rw [div_eq_mul_inv]; exact hmul 6 (w974735 (by norm_num) hx) (hinv 5 hx')
  have hβ : card β = n ^ X.s := by simp only [β, Fintype.card_fun, w999132, Fintype.card_fin]
  have hP : card (B × β) ≤ (g + 2) ^ (g + 2) := by
    rw [Fintype.card_prod, hβ]
    calc card B * n ^ X.s ≤ (g + 2) * (g + 2) ^ X.s :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (g + 2) ^ (X.s + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w134757 : card (B × β) ≤ w499190 7 := hP.trans (pow_le.trans (w583910 (by norm_num)))
  have w227776 : card β ≤ w499190 7 := (Fintype.card_le_of_surjective Prod.snd
    fun b => ⟨(a₀, b), rfl⟩).trans w134757
  have hcF : E.w889322 (w499190 7) c := ⟨(by omega : card τ ≤ g).trans (hgl 7),
    (by omega : card γ ≤ g).trans (hgl 7), fun l => hg 7 (hX.size.1 l)⟩
  choose Sf w430589 w146114 w773264 using fun p : B × β =>
    w265662 hR E (w499190 7) c (fun b => w399324 p.1 b / w399324 p.1 p.2) (full p.1 / w399324 p.1 p.2)
      (w399324 p.1 p.2 ≠ 0) hcF ⟨(by omega : card τ ≤ g).trans (hgl 7), w227776,
        fun b => hquot (w938225 p.1 b) (w938225 p.1 p.2)⟩ (hquot (w491845 p.1) (w938225 p.1 p.2))
      fun h => hX.base ▸ w145713 X.K X.κ X.fg k X.s δ X.D (fun a => (hδ a).1)
        (w647492 w251088 X) (ξ p.1) p.2 h
  let w798180 : Finset X.K := Finset.univ.biUnion Sf
  let i₁ : Finset X.K := Finset.univ.image fun p : B × β => w399324 p.1 p.2
  let i₂ : Finset X.K := Finset.univ.image fun p : B × β => (w399324 p.1 p.2)⁻¹
  let i₃ : Finset X.K := Finset.univ.image fun a => ι (w693344 w107538 (u a))
  let 𝒢 : Finset X.K := w798180 ∪ i₁ ∪ i₂ ∪ i₃ ∪ {ψ, ψ⁻¹}
  have w605167 : ∀ x, x ∈ w798180 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ 𝒢 := by
    intro x hx
    simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ψ, w798180, 𝒢, ⟨?_, ?_⟩, ?_, fun x hx => w605167 x (.inl hx), ?_⟩
  · have w835172 : w798180.card ≤ card (B × β) * w499190 8 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p, (Sf p).card ≤ ∑ _p : B × β, w499190 8 :=
            Finset.sum_le_sum fun p _ => (w865163 7) ▸ (w430589 p).1
        _ = card (B × β) * w499190 8 := by simp
    have e₁ : 𝒢.card ≤ (w798180 ∪ i₁ ∪ i₂ ∪ i₃).card + ({ψ, ψ⁻¹} : Finset X.K).card :=
      Finset.card_union_le _ _
    have e₂ := Finset.card_union_le (w798180 ∪ i₁ ∪ i₂) i₃
    have e₃ := Finset.card_union_le (w798180 ∪ i₁) i₂
    have e₄ := Finset.card_union_le w798180 i₁
    have f₁ : i₁.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₂ : i₂.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₃ : i₃.card ≤ card B := Finset.card_image_le.trans (by simp)
    have f₄ : ({ψ, ψ⁻¹} : Finset X.K).card ≤ 2 := Finset.card_le_two
    have := v456806 hG w835172 (w134757.trans (w583910 (by norm_num)))
      ((by omega : card B ≤ g).trans (hgl 8))
    rw [w865163] at this
    exact (by omega : 𝒢.card ≤ w499190 (8 + 1)).trans (w912113 9 (by norm_num))
  · intro x hx
    have w376869 : ∀ {x : X.K}, w854558 (w499190 8) y x → w854558 (G' g) y x :=
      w968506 (w912113 8 (by norm_num))
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact w376869 (w974735 (by norm_num) hψs)
      · rw [Finset.mem_singleton.mp hx]; exact w376869 (w974735 (by norm_num) w366857)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact w376869 (hg 8 (w513829 a).2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact w376869 (w974735 (by norm_num) (hinv 5 (w938225 p.1 p.2)))
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
      exact w376869 (by rw [← w865163]; exact (w430589 p).2 x hp)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact w376869 (w974735 (by norm_num) (w938225 p.1 p.2))
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hX.base ▸ w146114 p x hp
  intro F _ z h𝒢
  have hA : ∀ {x}, x ∈ w798180 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ z.A :=
    fun h => h𝒢 _ (w605167 _ h)
  have w920820 : ψ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inl rfl)))))
  have w763252 : ψ⁻¹ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inr rfl)))))
  have w934791 : ∀ a b, w399324 a b ∈ z.A ∧ (w399324 a b)⁻¹ ∈ z.A := fun a b =>
    ⟨hA (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))),
      hA (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))⟩
  have w569935 : ∀ a, ι (w693344 w107538 (u a)) ∈ z.A := fun a =>
    hA (.inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  refine ⟨right_ne_zero_of_mul_eq_one (v731530 z w920820 w763252 hψ), fun v r hr w612204 a => ?_⟩
  have w713276 : full a ≠ 0 := by rw [w865424]; exact mul_ne_zero hψ (w452776 a)
  obtain ⟨b₁, hb₁⟩ := w874694 X.K k X.s δ X.D (ξ a) w713276
  have hfA : full a ∈ z.A := by rw [w865424]; exact z.A.mul_mem w920820 (w569935 a)
  obtain ⟨b₀, w961853, hb, hb'⟩ := w030674 z v (G (w499190 7)) r (full a) (w399324 a) (w934791 a) hfA hb₁
    fun b₀ h0 hle => w773264 (a, b₀) F z
      (fun x hx => hA (.inl (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)))
      (fun b => by rw [div_eq_mul_inv]; exact z.A.mul_mem (w934791 a b).1 (w934791 a b₀).2)
      (by rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (w934791 a b₀).2) v r hr
      (fun x hx => w612204 x (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)) hle h0
  have w107972 : z.val ψ * z.val (ι (w693344 w107538 (u a))) = z.val (full a) := by
    rw [← v939105 z w920820 (w569935 a), w865424]
  have hlj : w693344 X.D (ι ∘ u a ∘ (e ∘ b₀)) = w399324 a b₀ := w119924 _ _
  have w093538 : (G (w499190 7) : ℝ) ≤ G' g := by
    exact_mod_cast (w865163 7).trans_le (w912113 8 (by norm_num))
  refine ⟨e ∘ b₀, by rw [hlj]; exact w961853, ?_, fun hna => ?_⟩
  · rw [hlj, w107972]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w093538 (by linarith))
      (v.nonneg _))
  · rw [hlj, w107972]
    exact hb' hna

end w439130.V.w618655.Field
