module
public import P.M00728
import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828.v786994 w439130.V.w214750
open w439130.V.w564828.w772755 (v333374 v440608 w585074)

section Word
variable {K : Type} [Field K] [CharZero K]

private theorem w177913 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    v333374 u x = u 0 (v333374 (fun j => u j.succ) x) := by
  simp [v333374, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

private theorem w995934 {m : ℕ} (u : Fin m → Derivation ℚ K K) {c : K} (hc : ∀ j, u j c = 0)
    (x : K) :
    v333374 u (c * x) = c * v333374 u x := by
  induction m with
  | zero => simp [v333374]
  | succ m ih =>
    rw [w177913, w177913, ih (fun j => u j.succ) (fun j => hc _), Derivation.leibniz, hc 0]
    simp

private theorem w600919 {r m : ℕ} (v : Fin r → Derivation ℚ K K) (a : Fin m → Fin r)
    {τ : Type} [Fintype τ] (c x : τ → K) (hc : ∀ l b, v b (c l) = 0) (h : ∑ l, c l * x l = 0) :
    ∑ l, c l * v333374 (v ∘ a) (x l) = 0 := by
  have h' := congrArg (v333374 (v ∘ a)) h
  rw [map_sum, map_zero] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => (w995934 (v ∘ a) (fun j => hc l (a j)) (x l)).symm

omit [CharZero K] in
private theorem w470777 {R : Type} [CommRing R] [Algebra R K] {n k : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent R t) (c : (Fin n → Fin k) → R)
    (h : ∑ l, algebraMap R K (c l) * v440608 t l = 0) : c = 0 := by
  classical
  let f : (Fin n → Fin k) → (Fin n →₀ ℕ) := fun l =>
    Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
  have hf : Function.Injective f := by
    intro l l' e
    funext j
    exact Fin.ext (by simpa [f] using DFunLike.congr_fun e j)
  let P : MvPolynomial (Fin n) R := ∑ l, MvPolynomial.monomial (f l) (c l)
  have hP : MvPolynomial.aeval t P = 0 := by
    rw [← h]
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, v440608]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.1 ht (hP.trans (map_zero _).symm)
  funext l
  have e := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (f l)) hP0
  simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hf.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using e

end Word

private theorem w442650 {α : Type} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : n ≤ S.ncard) :
    Nonempty (Fin n ↪ S) := by
  have : Finite S := hS
  have := Fintype.ofFinite S
  refine Function.Embedding.nonempty_of_card_le ?_
  rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]


private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : w854558 a y x) (hab : a ≤ b) : w854558 b y x := by
  obtain ⟨H, w152520, ⟨w795580, hsum⟩, w000881⟩ := h
  exact ⟨H, w152520, ⟨w795580.trans hab, hsum.trans (Nat.pow_le_pow_right two_pos hab)⟩, w000881⟩

private theorem w666759 {X : w289150} {a b : ℕ} (h : X.v074912 a) (hab : a ≤ b) : X.v074912 b := by
  have h' : v686540 a X.tov386368 X.y X.c X.w := h
  exact ⟨h'.indep, h'.base, h'.top, h'.card_le.trans hab, fun j => w968506 (h'.size.1 j) hab,
    fun l => w968506 (h'.size.2.1 l) hab, fun i => w968506 (h'.size.2.2 i) hab⟩

private theorem w805978 (expansion : w306177) (X : w289150) {g r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (w573381 : X.w026923 g v) : r ≤ X.s := by
  classical
  have w477261 : Set.range v ≤ Submodule.span X.K
      ((Finset.univ.image X.D : Finset (Derivation ℚ X.K X.K)) : Set (Derivation ℚ X.K X.K)) := by
    rintro _ ⟨a, rfl⟩
    rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ (v a) (w573381.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span' v w573381.2.1 _ w477261
  rw [Cardinal.mk_fin] at h
  have h' : (Finset.univ.image X.D).card ≤ X.s := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin X.s))) (f := X.D)
  have h2 : (r : Cardinal) ≤ (X.s : Cardinal) :=
    h.trans (Nat.cast_le.2 (le_trans (Fintype.card_coe _).le h'))
  exact_mod_cast h2

private theorem w337325 (X : w289150) {r k : ℕ} (hrs : r ≤ X.s) {σ : Type} [Finite σ]
    (Z : σ → X.K) (hrel : ∀ i : Fin (r + 1) → Fin X.s, ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧
      (∀ l, c l ∈ Set.range Z) ∧ ∑ l, c l * v440608 (X.T ∘ i) l = 0) :
    ∃ t : Fin (X.s - r) → X.K, AlgebraicIndependent X.κ t ∧ ∀ j, t j ∈ Set.range Z := by
  classical
  obtain ⟨u, hu⟩ := (AlgebraicIndependent.matroid X.κ X.K).exists_isBasis (Set.range Z)
  obtain ⟨hui, w862832, w357037⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hu
  have w764059 : u.Finite := (Set.finite_range Z).subset w862832
  by_cases hcard : X.s - r ≤ u.ncard
  · obtain ⟨e⟩ := w442650 w764059 hcard
    exact ⟨fun j => (e j : X.K), hui.comp e e.injective, fun j => w862832 (e j).2⟩
  exfalso
  push Not at hcard
  have halg : Algebra.IsAlgebraic (Algebra.adjoin X.κ (u ∪ Set.range X.T)) X.K := by
    have hT := X.basis.isAlgebraic
    exact ⟨fun a => (hT.isAlgebraic a).adjoin_of_forall_isAlgebraic
      (fun x hx => absurd (Set.subset_union_right hx.1) hx.2)⟩
  obtain ⟨B, huB, w541748, hB⟩ :=
    exists_isTranscendenceBasis_between u (u ∪ Set.range X.T) Set.subset_union_left hui
  have w314780 : Cardinal.mk B = X.s := by
    rw [hB.cardinalMk_eq_trdeg, ← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have w351976 : B.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (w314780 ▸ Cardinal.natCast_lt_aleph0)
  have w109975 : B.ncard = X.s := by
    rw [← Nat.card_coe_set_eq, Nat.card, w314780, Cardinal.toNat_natCast]
  have hdiff : r + 1 ≤ (B \ u).ncard := by
    rw [Set.ncard_sdiff huB w764059, w109975]
    omega
  obtain ⟨e⟩ := w442650 (S := B \ u) w351976.sdiff hdiff
  have hT : ∀ j, ∃ i, X.T i = (e j : X.K) := fun j => by
    obtain ⟨h1, h2⟩ := (e j).2
    rcases w541748 h1 with h | ⟨i, hi⟩
    · exact absurd h h2
    · exact ⟨i, hi⟩
  choose i hi using hT
  let F : Fin (r + 1) ⊕ u → B := Sum.elim (fun j => ⟨e j, (e j).2.1⟩) (Set.inclusion huB)
  have hF : Function.Injective F := by
    rintro (j | x) (j' | x') h <;> have h' := congrArg Subtype.val h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, Set.coe_inclusion] at h'
    · exact congrArg Sum.inl (e.injective (Subtype.ext h'))
    · exact absurd (show (e j : X.K) ∈ u from h' ▸ x'.2) (e j).2.2
    · exact absurd (show (e j' : X.K) ∈ u from h'.symm ▸ x.2) (e j').2.2
    · exact congrArg Sum.inr (Subtype.ext h')
  have hind : AlgebraicIndependent X.κ (Sum.elim (X.T ∘ i) (fun x : u => (x : X.K))) := by
    have h := hB.1.comp F hF
    convert h using 1
    funext p
    rcases p with j | x
    · simp [F, hi]
    · simp [F]
  have ht := (AlgebraicIndependent.sumElim_iff.1 hind).2
  generalize hR : Set.range (fun x : u => (x : X.K)) = R at ht
  have w286941 : R = u := hR ▸ Subtype.range_coe
  subst w286941
  have ht' := ht.subalgebraAlgebraicClosure
  obtain ⟨c, hc0, w230147, w863149⟩ := hrel i
  have hmem : ∀ l, c l ∈ Subalgebra.algebraicClosure (Algebra.adjoin X.κ R) X.K :=
    fun l => w357037 _ (w230147 l)
  apply hc0
  have h0 := w470777 ht' (fun l => ⟨c l, hmem l⟩) w863149
  funext l
  exact congrArg Subtype.val (congrFun h0 l)


private theorem w479197 {G : ℕ → ℕ} (hG : w767388 G) (w727006 : v074912.v602443 G) (w160254 : w405352 G)
    (short : w708222) (X : w289150) {r g k : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hX : X.v074912 g) (w573381 : X.w026923 g v) (hk : k ≤ g) (hrs : r ≤ X.s) (i : Fin (r + 1) → Fin X.s)
    (hi : ¬ w585074 v (v440608 (k := k) (X.T ∘ i))) :
    ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧
      ∑ l, c l * v440608 (X.T ∘ i) l = 0 ∧ ∀ l, w854558 (G^[7] g) X.y (c l) := by
  classical
  set x : (Fin (r + 1) → Fin k) → X.K := v440608 (k := k) (X.T ∘ i) with w099048
  let P : ((Fin (r + 1) → Fin k) → X.K) → Prop := fun c =>
    c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧ ∑ l, c l * x l = 0
  have hex : ∃ n, ∃ c, P c ∧ (Finset.univ.filter fun l => c l ≠ 0).card = n := by
    unfold w585074 at hi
    push Not at hi
    obtain ⟨c, hcc, hcs, hc0⟩ := hi
    exact ⟨_, c, ⟨hc0, hcc, hcs⟩, rfl⟩
  obtain ⟨c, ⟨hc0, hcc, hcs⟩, hcard⟩ := Nat.find_spec hex
  have w159613 : ∀ c', P c' → Nat.find hex ≤ (Finset.univ.filter fun l => c' l ≠ 0).card :=
    fun c' hc' => Nat.find_min' hex ⟨c', hc', rfl⟩
  obtain ⟨l₀, w645006⟩ := Function.ne_iff.1 hc0
  have hl₀ : c l₀ ≠ 0 := w645006
  set d : (Fin (r + 1) → Fin k) → X.K := fun l => c l * (c l₀)⁻¹ with hd
  have hdc : ∀ l b, v b (d l) = 0 := fun l b => by
    simp [hd, Derivation.leibniz, Derivation.leibniz_inv, hcc]
  have w579870 : d l₀ = 1 := mul_inv_cancel₀ hl₀
  have hds : ∑ l, d l * x l = 0 := by
    have e : ∑ l, d l * x l = (∑ l, c l * x l) * (c l₀)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by simp only [hd]; ring
    rw [e, hcs, zero_mul]
  have w994962 : ∀ l, d l ≠ 0 ↔ c l ≠ 0 := fun l => by simp [hd, hl₀]
  let p : (Fin (r + 1) → Fin k) → Prop := fun l => d l ≠ 0 ∧ l ≠ l₀
  let x' : {l // p l} → X.K := fun l => x l
  have hind : w585074 v x' := by
    intro e w682459 w162504
    by_contra w713276
    let e' : (Fin (r + 1) → Fin k) → X.K := fun l => if h : p l then e ⟨l, h⟩ else 0
    have hsum : ∑ l, e' l * x l = ∑ l : {l // p l}, e l * x' l := by
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun l => e' l * x l)]
      have h2 : ∑ l : {l // ¬ p l}, e' l * x l = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [e', l.2]
      rw [h2, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [e', l.2, x']
    have hP : P e' := by
      refine ⟨?_, fun l b => ?_, hsum.trans w162504⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 w713276
        intro h0
        apply hl
        have := congrFun h0 l.1
        simpa [e', l.2] using this
      · by_cases h : p l
        · simp only [e', h, dite_true]
          exact w682459 _ b
        · simp only [e', h, dite_false, map_zero]
    have hlt : (Finset.univ.filter fun l => e' l ≠ 0).card < Nat.find hex := by
      calc (Finset.univ.filter fun l => e' l ≠ 0).card
          ≤ ((Finset.univ.filter fun l => c l ≠ 0).erase l₀).card := by
            refine Finset.card_le_card fun l hl => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hp : p l := by
              by_contra h
              exact hl (by simp [e', h])
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp.2, (w994962 l).1 hp.1⟩
        _ < (Finset.univ.filter fun l => c l ≠ 0).card :=
            Finset.card_erase_lt_of_mem (by simp [hl₀])
        _ = Nat.find hex := hcard
    exact absurd (w159613 e' hP) (not_le.2 hlt)
  obtain ⟨m, a, hm, w557112⟩ := short X.K r {l // p l} v x' hind
  set W : Matrix {l // p l} {l // p l} X.K := Matrix.of fun b l => v333374 (v ∘ a b) (x' l) with hW
  set u : {l // p l} → X.K := fun b => v333374 (v ∘ a b) (x l₀) with hu
  have w317217 : W.mulVec (fun l : {l // p l} => d l) = -u := by
    funext b
    have h := w600919 v (a b) d x hdc hds
    rw [← Fintype.sum_subtype_add_sum_subtype p] at h
    have h2 : ∑ l : {l // ¬ p l}, d l * v333374 (v ∘ a b) (x l) = u b := by
      rw [Fintype.sum_eq_single ⟨l₀, fun h => h.2 rfl⟩]
      · simp [w579870, u]
      · intro l hl
        have h0 : d l = 0 := by
          by_contra h0
          exact l.2 ⟨h0, fun e => hl (Subtype.ext e)⟩
        simp [h0]
    rw [h2] at h
    simp only [Matrix.mulVec, dotProduct, hW, Matrix.of_apply, Pi.neg_apply]
    have h3 : ∑ l : {l // p l}, v333374 (v ∘ a b) (x' l) * d l =
        ∑ l : {l // p l}, d l * v333374 (v ∘ a b) (x l) := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h3]
    exact eq_neg_of_add_eq_zero_left h
  have w050337 : (fun l : {l // p l} => d l) = (W.det)⁻¹ • Matrix.cramer W (-u) := by
    apply Matrix.mulVec_injective_of_det_ne_zero w557112
    rw [w317217, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ w557112, one_smul]
  have hXs : v686540 g X.tov386368 X.y X.c X.w := hX
  let E : w198150 := w198150.mk X.K (Fin X.m ⊕ Fin X.s) X.y hXs.indep
  have w441847 : ∀ n, G (G^[n] g) = G^[n + 1] g := fun n => (Function.iterate_succ_apply' G n g).symm
  have up : ∀ {n n' : ℕ} {z : X.K}, w854558 (G^[n] g) X.y z → n ≤ n' →
      w854558 (G^[n'] g) X.y z :=
    fun h hn => w968506 h (hG.w324033 hn le_rfl)
  have hsg : X.s ≤ g := le_trans (Nat.le_add_left _ _) hXs.card_le
  have w346044 : Fintype.card (Fin (r + 1) → Fin k) ≤ G g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc k ^ (r + 1) ≤ (g + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have w002419 : Fintype.card {l // p l} ≤ G g :=
    (Fintype.card_subtype_le p).trans w346044
  have w795580 : (r + 1) * k ≤ G g :=
    calc (r + 1) * k ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (g + 2) ^ (g + 2) := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hT : ∀ j, w854558 (G^[1] g) X.y (X.T j) :=
    fun j => w968506 (hXs.size.2.2 j) (hG.w016201 1 g)
  have hx : ∀ l, w854558 (G^[2] g) X.y (x l) := by
    intro l
    rw [← w441847 1]
    refine (w727006.2.1 E (G^[1] g) (Fin (r + 1))).1 (X.T ∘ i) (x l) (fun j => hT (i j)) ?_
    let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
    refine ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨by simp, by simpa using Nat.one_le_two_pow⟩,
      by simp, ?_⟩
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (l j).2.le]
        _ = (r + 1) * k := by simp
        _ ≤ G^[1] g := w795580
    · simp only [MvPolynomial.support_monomial, one_ne_zero, reduceIte, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [f, w099048, v440608]
  have w601594 : ∀ (b : {l // p l}) (l : Fin (r + 1) → Fin k),
      w854558 (G^[3] g) X.y (v333374 (v ∘ a b) (x l)) := by
    intro b l
    rw [← w441847 2]
    refine w160254 X (G^[2] g) (m b) (v ∘ a b) (x l) (w666759 hX (hG.w016201 2 g)) ?_ ?_ (hx l)
    · exact ((hm b).le.trans w002419).trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
    · exact fun j => ⟨w573381.1 _, fun t => w968506 (w573381.2.2 _ t) (hG.w016201 2 g)⟩
  have hneg : ∀ b, w854558 (G^[4] g) X.y ((-u) b) := by
    intro b
    rw [← w441847 3]
    exact (w727006.1 E (G^[3] g) _ _ (w601594 b l₀) (w601594 b l₀)).2.2.1
  have w212273 : Fintype.card {l // p l} ≤ G^[4] g :=
    w002419.trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
  have w952942 : w854558 (G^[5] g) X.y W.det := by
    rw [← w441847 4]
    exact (w727006.2.1 E (G^[4] g) {l // p l}).2 W w212273 fun b l =>
      up (n' := 4) (w601594 b l) (by norm_num)
  have w762987 : ∀ l, w854558 (G^[5] g) X.y (W.updateCol l (-u)).det := by
    intro l
    rw [← w441847 4]
    refine (w727006.2.1 E (G^[4] g) {l // p l}).2 _ w212273 fun b l' => ?_
    by_cases h : l' = l
    · subst h; simpa using hneg b
    · rw [Matrix.updateCol_ne h]
      exact up (n' := 4) (w601594 b l') (by norm_num)
  have hinv : w854558 (G^[6] g) X.y (W.det)⁻¹ := by
    rw [← w441847 5]
    exact (w727006.1 E (G^[5] g) _ _ w952942 w952942).2.2.2.1
  have hint : ∀ n : ℤ, n.natAbs ≤ 1 → w854558 (G^[7] g) X.y (n : X.K) := by
    intro n hn
    have h := (w727006.1 E (G^[2] g) _ _ (hx l₀) (hx l₀)).2.2.2.2.2 n (hn.trans Nat.one_le_two_pow)
    rw [w441847 2] at h
    exact up h (by norm_num)
  refine ⟨d, fun h => by simpa [w579870] using congrFun h l₀, hdc, hds, fun l => ?_⟩
  by_cases hl : p l
  · have e : d l = (W.det)⁻¹ * (W.updateCol ⟨l, hl⟩ (-u)).det := by
      have := congrFun w050337 ⟨l, hl⟩
      rw [Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul] at this
      exact this
    rw [e, ← w441847 6]
    exact (w727006.1 E (G^[6] g) _ _ hinv (up (n' := 6) (w762987 _) (by norm_num))).2.1
  · by_cases h0 : l = l₀
    · subst h0
      simpa [w579870] using hint 1 le_rfl
    · have : d l = 0 := by
        by_contra h
        exact hl ⟨h, h0⟩
      simpa [this] using hint 0 (by simp)


theorem w234705 : w890596 := by
  intro expansion short G G' hlift w727006 w160254 X r g k v hX w573381 hk
  by_cases h : ∃ i : Fin (r + 1) → Fin X.s, w585074 v (v440608 (k := k) (X.T ∘ i))
  · exact Or.inr h
  left
  push Not at h
  have hrs := w805978 expansion X w573381
  choose c hc0 hcc hcs hcz using fun i =>
    w479197 hlift.1 w727006 w160254 short X hX w573381 hk hrs i (h i)
  let Z : (Fin (r + 1) → Fin X.s) × (Fin (r + 1) → Fin k) → X.K := fun p => c p.1 p.2
  obtain ⟨t, ht, w400802⟩ := w337325 X hrs Z
    (fun i => ⟨c i, hc0 i, fun l => ⟨(i, l), rfl⟩, hcs i⟩)
  refine ⟨X.s - r, t, Nat.sub_add_cancel hrs, ht, fun j => ?_, fun a j => ?_⟩
  · obtain ⟨⟨i, l⟩, e⟩ := w400802 j
    rw [← e]
    exact w968506 (hcz i l) (hlift.le le_rfl (by norm_num))
  · obtain ⟨⟨i, l⟩, e⟩ := w400802 j
    rw [← e]
    exact hcc i l a


end w439130.V.w214750.w772755
