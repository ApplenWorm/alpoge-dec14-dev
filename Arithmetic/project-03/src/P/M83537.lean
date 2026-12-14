module
public import P.M08957
public import P.M88140
public import P.M21709

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]
variable {io : Type} [Fintype io] {A : w385141 k L} {n c : ℕ} {e : io → L}

omit [IsAlgClosed k] [w523590 k L] in
private theorem w411840 {G : k[X][Y]} {d : ℕ} (h : w856334 d G) (j : ℕ) :
    (G.coeff j).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_contra w713276
    have := h i j w713276
    omega

private theorem w625556 (P : v921748 k L) {x : L} (hx : P.1 x ≤ 1) (N : k[X]) :
    P.1 (aeval x N) ≤ 1 ∧ P.ev (aeval x N) = N.eval (P.ev x) := by
  induction N using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact ⟨w425345 P a, P.w362701 (by simp)⟩
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.w265443 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.w254328 h.1 hx, h.2]⟩

private theorem w882905 (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n)
    (P : v921748 k L) : ¬w169090 A ≤ w169090 (A - v749107 P) := by
  intro h
  have h₁ := w691504 (D := A) (by omega)
  have h₂ := w691504 (D := A - v749107 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have hle : A - v749107 P ≤ A := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  rw [v750528, le_antisymm (w916034 hle) h, ← v750528, map_sub, Finsupp.degree_single] at h₂
  omega

private theorem w524903 (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n)
    (hc : w368040 k c) (he : Submodule.span k (Set.range e) = w169090 A) (T : Finset (v921748 k L))
    (hT : T.card ≤ c) : ∃ la : io → Fin (c + 1), ∀ P ∈ T, w279540 A (w807636 e la) P := by
  obtain ⟨la, hla⟩ := w809020 hc e T hT (fun P => w169090 (A - v749107 P)) fun P _ => by
    rw [he]
    exact w882905 hA hg P
  exact ⟨la, fun P hP => (w353837 (he ▸ w060966 e la)).2 (hla P hP)⟩

omit [IsAlgClosed k] [w523590 k L] in
private theorem w952167 (w331111 la₁ la₂ : io → Fin (c + 1)) :
    w816767 e ![w331111, la₁, la₂] = ![w807636 e w331111, w807636 e la₁, w807636 e la₂] := by
  funext i
  fin_cases i <;> rfl

theorem w309494 {n₀ : ℕ} (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n)
    (hc : w368040 k c) (hn₀ : 1 ≤ n₀) (w621878 : n₀ * n + n ≤ c)
    (he : Submodule.span k (Set.range e) = w169090 A) (T : Finset (v921748 k L)) (hcard : T.card ≤ n₀) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), w788771 A (w816767 e la) G ∧
      ∀ P ∈ T, w966096 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G P := by
  classical
  obtain ⟨T', hT', w439582, hsub⟩ :
      ∃ T' : Finset (v921748 k L), T'.Nonempty ∧ T'.card ≤ n₀ ∧ T ⊆ T' := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨P⟩ := (w495316 (k := k) (F := L)).nonempty
      exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hn₀, Finset.empty_subset _⟩
    · exact ⟨T, hT, hcard, subset_rfl⟩
  have w240377 : n₀ ≤ c := by nlinarith
  obtain ⟨w331111, w908311⟩ := w524903 hA hg hc he T' (w439582.trans w240377)
  obtain ⟨la₁, la₂, G, hG, w926297⟩ := w498830 hA hg hc w621878 he T' hT' w439582
    (he ▸ w060966 e w331111) w908311
  refine ⟨![w331111, la₁, la₂], G, by rw [w952167]; exact hG, fun P hP => ?_⟩
  rw [w952167]
  exact w926297 P (hsub hP)

theorem w042874 (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n)
    (hc : w368040 k c) (w621878 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = w169090 A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), w788771 A (w816767 e la) G ∧
      ∀ P, P.v121985 (w816767 e la 0) + A P ≤ 1 := by
  classical
  have hn : 1 ≤ n := by omega
  have w341115 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have w777271 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have w428469 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  obtain ⟨la, G, hG, -⟩ := w309494 (c := 2 * n) (n₀ := 1) (T := ∅) hA hg
    (hc.mono (by omega)) le_rfl (by omega) he (by simp)
  have w875819 : G.natDegree = n := by have := hG.v416253; omega
  have w595136 := hG.w284285.w297035 hG.w346957
  have w936500 : (w650994 G.natDegree G).natDegree ≤ 2 * n ^ 2 := by
    rw [← w875819]
    exact w880626 (w411840 hG.w639936)
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n ^ 2 + 1), (w650994 G.natDegree G).eval (-((a : ℕ) : k)) ≠ 0 := by
    by_contra! H
    have hinj := (hc.mono (by omega : 2 * n ^ 2 ≤ c)).v109856
    have hsub : (Finset.univ.image fun a : Fin (2 * n ^ 2 + 1) => -((a : ℕ) : k)) ⊆
        (w650994 G.natDegree G).roots.toFinset := fun r hr => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      exact Multiset.mem_toFinset.2 ((mem_roots w595136).2 (H a))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b h => hinj (neg_injective h), Finset.card_univ,
      Fintype.card_fin] at h₁
    have h₂ := (Multiset.toFinset_card_le _).trans (card_roots' (w650994 G.natDegree G))
    omega
  set s := w816767 e la with hs
  set b : k := ((a : ℕ) : k) with hb
  obtain ⟨hs0, -⟩ := hG.v915263
  have w700477 : ∀ i, (la 1 i : ℕ) + a * la 0 i < c + 1 := fun i => by
    have h₁ := (la 1 i).isLt
    have h₀ := (la 0 i).isLt
    have hlt := a.isLt
    calc (la 1 i : ℕ) + a * la 0 i ≤ 2 * n + 2 * n ^ 2 * (2 * n) := by gcongr <;> omega
      _ < c + 1 := by nlinarith
  let w331111 : io → Fin (c + 1) := fun i => ⟨la 1 i + a * la 0 i, w700477 i⟩
  have hs₀ : w807636 e w331111 = (w125730 s + algebraMap k L b) * s 0 := by
    rw [add_mul, w125730, div_mul_cancel₀ _ hs0]
    simp only [w807636, w331111, hs, w816767, hb, map_natCast, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hxb : w125730 s + algebraMap k L b ≠ 0 := fun h =>
    w148549.1 hG.transcendental ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have w713276 : w807636 e w331111 ≠ 0 := by rw [hs₀]; exact mul_ne_zero hxb hs0
  have hbound : ∀ P : v921748 k L, P.v121985 (w807636 e w331111) + A P ≤ 1 := by
    intro P
    by_cases h0 : w279540 A (s 0) P
    · have hx : P.1 (w125730 s) ≤ 1 := (hG.w709603 P).2 h0
      have hxa : P.v121985 (w125730 s + algebraMap k L b) ≤ 1 := by
        by_cases hlt : P.1 (w125730 s + algebraMap k L b) < 1
        · have w000881 : P.ev (w125730 s) = -b := P.w362701 (by rwa [map_neg, sub_neg_eq_add])
          have w597734 := w625556 P hx (w650994 G.natDegree G)
          have w374197 : P.1 (aeval (w125730 s) (w650994 G.natDegree G)) = 1 := by
            refine le_antisymm w597734.1 (not_lt.1 fun hlt' => ha ?_)
            rw [← w000881, ← w597734.2]
            exact (P.w406644 w597734.1).2 hlt'
          have h1 := (hG.w284285.w870109 hx w374197).w318532 hG.w284285.monic
            hG.w284285.aeval_eq_zero hG.w284285.w477668
          rw [w000881, map_neg, sub_neg_eq_add] at h1
          exact h1.le
        · have h₁ : 0 ≤ P.v121985 (w125730 s + algebraMap k L b) :=
            (P.w866371 _).2 (P.1.map_add_le hx (w425345 P b))
          have h₂ : ¬0 < P.v121985 (w125730 s + algebraMap k L b) := fun h => hlt ((P.v456744 hxb).1 h)
          omega
      rw [hs₀, P.v232594 hxb hs0, (w788324 hs0).1 h0]
      omega
    · have h1 : w279540 A (s 1) P := (hG.free P).resolve_left h0
      have hlt : P.1 (algebraMap k L b * s 0) < P.1 (s 1) := by
        rw [map_mul, h1]
        exact (mul_le_of_le_one_left' (w425345 P b)).trans_lt
          (lt_of_le_of_ne (w459524.1 (hG.mem 0) P) h0)
      have hex : w279540 A (w807636 e w331111) P := by
        rw [hs₀, add_mul, w125730, div_mul_cancel₀ _ hs0, w279540,
          P.1.map_add_eq_of_lt_left hlt]
        exact h1
      rw [(w788324 w713276).1 hex]
      omega
  obtain ⟨Z, -, w512847⟩ := w869521 (he ▸ w060966 e w331111) w713276
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨la₁, la₂, G', hG', -⟩ := w498830 (n₀ := 1) hA hg hc (by omega) he {P₀}
    (Finset.singleton_nonempty _) (by simp) (he ▸ w060966 e w331111) fun P hP => by
      rw [Finset.mem_singleton.1 hP]
      by_contra h
      exact hP₀ ((w512847 P₀).2 h)
  exact ⟨![w331111, la₁, la₂], G', by rw [w952167]; exact hG', hbound⟩

theorem w788771.w848947 {s : Fin 3 → L} {G : k[X][Y]} (h : w788771 A s G)
    (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n) (hc : w368040 k c) (w621878 : 8 * n ^ 4 ≤ c)
    (he : Submodule.span k (Set.range e) = w169090 A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G' : k[X][Y]), w788771 A (w816767 e la) G' ∧
      ∀ P : v921748 k L, (P.1 (w125730 s) ≤ 1 ∧ P.1 (aeval (w125730 s) (w650994 n G)) = 1) ∨
        w966096 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G' P := by
  classical
  have hn : 1 ≤ n := by omega
  have w777271 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have w428469 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  have w875819 : G.natDegree = n := by have := h.v416253; omega
  have w595136 : w650994 n G ≠ 0 := w875819 ▸ h.w284285.w297035 h.w346957
  have w936500 : (w650994 n G).natDegree ≤ 2 * n ^ 2 :=
    w880626 (w875819 ▸ w411840 h.w639936)
  obtain ⟨hs0, -⟩ := h.v915263
  obtain ⟨Z₀, w901225, w934513⟩ := w869521 (h.mem 0) hs0
  have w509380 : ∀ r : k, ∃ Z : Finset (v921748 k L), Z.card ≤ n ∧
      ∀ P, P.1 (w125730 s) ≤ 1 → P.1 (w125730 s - algebraMap k L r) < 1 → P ∈ Z := by
    intro r
    have hfac : s 1 - algebraMap k L r * s 0 = (w125730 s - algebraMap k L r) * s 0 := by
      rw [sub_mul, w125730, div_mul_cancel₀ _ hs0]
    have hmem : s 1 - algebraMap k L r * s 0 ∈ w169090 A := by
      rw [← Algebra.smul_def]
      exact sub_mem (h.mem 1) (Submodule.smul_mem _ r (h.mem 0))
    have hxr : w125730 s - algebraMap k L r ≠ 0 := fun h' =>
      w148549.1 h.transcendental ⟨r, (sub_eq_zero.1 h').symm⟩
    obtain ⟨Z, w512847, hZ'⟩ := w869521 hmem (by rw [hfac]; exact mul_ne_zero hxr hs0)
    refine ⟨Z, by omega, fun P hx hlt => (hZ' P).2 fun hex => hlt.ne ?_⟩
    rw [w279540, hfac, map_mul, (h.w709603 P).1 hx] at hex
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hex.trans (one_mul _).symm)
  choose w430761 w509380 using w509380
  let T := Z₀ ∪ (w650994 n G).roots.toFinset.biUnion w430761
  have hT : T.card ≤ 2 * n ^ 3 + n :=
    calc T.card ≤ Z₀.card + ((w650994 n G).roots.toFinset.biUnion w430761).card :=
          Finset.card_union_le _ _
      _ ≤ n + (w650994 n G).roots.toFinset.card * n :=
          add_le_add (by omega) (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => (w509380 r).1)
      _ ≤ n + 2 * n ^ 2 * n := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans w936500)
      _ = 2 * n ^ 3 + n := by ring
  obtain ⟨la, G', hG', w926297⟩ := w309494 (n₀ := 2 * n ^ 3 + n) hA hg hc (by omega)
    (by nlinarith) he T hT
  refine ⟨la, G', hG', fun P => ?_⟩
  by_cases hP : P ∈ T
  · exact Or.inr (w926297 P hP)
  · have h0 : w279540 A (s 0) P := by
      by_contra h0
      exact hP (Finset.mem_union_left _ ((w934513 P).2 h0))
    have hx := (h.w709603 P).2 h0
    have w000881 := w625556 P hx (w650994 n G)
    refine Or.inl ⟨hx, le_antisymm w000881.1 (not_lt.1 fun hlt => hP ?_)⟩
    have hr : (w650994 n G).eval (P.ev (w125730 s)) = 0 := w000881.2 ▸ (P.w406644 w000881.1).2 hlt
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_,
      Multiset.mem_toFinset.2 ((mem_roots w595136).2 hr), (w509380 _).2 P hx (P.w350113 hx)⟩)

theorem w648506 (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n) (hc : w368040 k c)
    (w621878 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = w169090 A) :
    ∃ (la la' : Fin 3 → io → Fin (c + 1)) (G G' : k[X][Y]), w788771 A (w816767 e la) G ∧
      w788771 A (w816767 e la') G' ∧ (∀ P, P.v121985 (w816767 e la 0) + A P ≤ 1) ∧
      (∀ P : v921748 k L, (P.1 (w125730 (w816767 e la)) ≤ 1 ∧
          P.1 (aeval (w125730 (w816767 e la)) (w650994 n G)) = 1) ∨
        w966096 (w125730 (w816767 e la')) (w949413 (w816767 e la')) G' P) ∧
      ∀ P, w966096 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G P ∨
        w966096 (w125730 (w816767 e la')) (w949413 (w816767 e la')) G' P := by
  obtain ⟨la, G, hG, w920755⟩ := w042874 hA hg hc w621878 he
  obtain ⟨la', G', hG', w365556⟩ := hG.w848947 hA hg hc w621878 he
  have w875819 : G.natDegree = n := by have := hG.v416253; omega
  refine ⟨la, la', G, G', hG, hG', w920755, w365556, fun P => (w365556 P).imp_left fun hP => ?_⟩
  exact hG.w284285.w870109 hP.1 (by rw [w875819]; exact hP.2)

end w439130.w250134
