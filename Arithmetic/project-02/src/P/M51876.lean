import P.M36931
import P.M88854

noncomputable section

namespace w439130.w618655.w752228

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420 MvPolynomial
open scoped Classical

section
variable {P : Type} [v074912 P] {S : P → v088177} {n : P → ℕ}

theorem w156642 (w851052 : w013036) (wl : w243578) (hS : w733139 S) (hn : w733139 n) :
    w077656 ((w289150.v929462 P).v952775 fun π => v810589 (S π) (n π) ⊕ v167553 (S π)) fun _ x C =>
      w662836 (x.2 ∘ .inl) (x.2 ∘ .inr) C.z := fun _ ρ _ hC =>
  have h := (w851052.defs.var (Γ := .v929462 P) fun π => v810589 (S π) (n π) ⊕ v167553 (S π)).pull ρ
  w670437 w851052 wl hC (hS.comp ρ.w050328) (hn.comp ρ.w050328) (.intro fun _ ρ' j => (h.v601682 ρ' fun π => .inl (j π) :))
    (.intro fun _ ρ' j => (h.v601682 ρ' fun π => .inr (j π) :))

theorem w863380 (w851052 : w013036) (wl : w243578) (hS : w733139 S) (hn : w733139 n) {n' a : P → ℕ} (hn' : w733139 n') (ha : w733139 a)
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (S π).s) ℤ) (hp : ∀ π j, w467944 (p π j) ≤ a π) :
    w065599 (fun π => v810589 (S π) (n π) ⊕ v167553 (S π)) fun π => v667774 (p π) := by
  have h := w851052.defs.var (Γ := .v929462 P) fun π => v810589 (S π) (n π) ⊕ v167553 (S π)
  have hc : w431947 ((w289150.v929462 P).v952775 fun π => v810589 (S π) (n π) ⊕ v167553 (S π)) (fun π => v810589 (S π) (n π))
      fun _ x => x.2 ∘ .inl := .intro fun _ ρ j => (h.v601682 ρ fun π => .inl (j π) :)
  have h1 := wl.w277042 (Γ := (w289150.v929462 P).v952775 fun π => v810589 (S π) (n π) ⊕ v167553 (S π)) p (v975481 hS).s (v975481 hS).r hn'
    ha hp (w754206 hc) (w211785 hc)
  have h2 := w851052.cur.ex (Γ := (w289150.v929462 P).v952775 fun π => v810589 (S π) (n π) ⊕ v167553 (S π)) ((w733139.const 2).mul hn)
    (w156642 w851052 wl hS hn)
  exact w851052.defs.and h1 h2

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem w908261 : Function.Injective (box (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (DFunLike.congr_fun h 0)) (Fin.ext (DFunLike.congr_fun h 1))

theorem w626778 (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) :
    aeval z (∑ t, monomial (box t) (a t)) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Algebra.smul_def]
  rfl

theorem w004597 (a : Fin (n + 1) × Fin (n + 1) → k) (t) :
    (∑ t, monomial (box t) (a t) : MvPolynomial (Fin 2) k).coeff (box t) = a t := by
  simp [coeff_monomial, w908261.eq_iff]

theorem w755492 {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : w285463.w486150 n z G) :
    v827334 (fun t : Fin (n + 1) × Fin (n + 1) => G.coeff (box t)) z := by
  have e : G = ∑ t : Fin (n + 1) × Fin (n + 1), monomial (box t) (G.coeff (box t)) := by
    ext μ
    by_cases hμ : ∃ t : Fin (n + 1) × Fin (n + 1), box t = μ
    · obtain ⟨t, rfl⟩ := hμ
      rw [w004597]
    · have h0 : G.coeff μ = 0 := by
        by_contra h0
        have h1 (j) : μ j ≤ n := (monomial_le_degreeOf j (mem_support_iff.mpr h0)).trans
          ((degreeOf_le_totalDegree G j).trans h.2.2.2)
        exact hμ (w664375 μ (h1 0) (h1 1))
      push Not at hμ
      simp [h0, coeff_monomial, hμ]
  refine ⟨fun h0 => h.2.1 ?_, ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun t _ => by rw [show G.coeff (box t) = 0 from congrFun h0 t, map_zero]
  · rw [← w626778, ← e]
    exact h.2.2.1

variable {S : v088177}

theorem w175262 [w030724 k K] (w032096 : v743419) (c : v810589 S n → k) {z : Fin 2 → K} {X : Frame k K}
    {e : ∀ w, Fin (dim S.g w) → K} (hf : v414455 S.g S.n₀ S.n₁ S.L S.L z X (w715738 c) e) : {t | Core c X e t}.Countable := by
  rcases Set.eq_empty_or_nonempty {t | Core c X e t} with h | ⟨_, f, Q, o, -⟩
  · rw [h]
    exact Set.countable_empty
  obtain ⟨Z, w512847⟩ := w032096 k K S.g S.n₀ S.n₁ S.m S.s S.r S.L S.L S.L' S.L₁ z X _ e (w088792 c) hf o.low.2.2.2 o.w253013.2.1
    o.w253013.2.2 _ _ o.basis.1 o.basis.2
  let T := Subfield.closure ((Z : Set k) ∪ Set.range c)
  have hT : (T : Set k).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr
      (Z.countable_toSet.union (Set.countable_range c))) le_rfl))
  have hc (i) : c i ∈ T := Subfield.subset_closure (.inr ⟨i, rfl⟩)
  refine (Set.countable_pi fun _ : v167553 S => hT).mono ?_
  rintro _ ⟨f', Q', o', rfl⟩ i
  refine w408226 (w512847 T (fun a ha => Subfield.subset_closure (.inl ha)) S.A _ (w683317 c) S.M S.M' S.M₁ S.σ S.σ' S.σ₁
    _ _ _ _ _ (fun _ => hc _) (fun ν w i j => ?_) (w996675 c X e f' Q') rfl o').1 i
  unfold w683317
  split_ifs
  exacts [hc _, T.zero_mem]

theorem w516142 [w030724 k K] (w032096 : v743419) (w344810 : v722125) (c : v810589 S n → k) (z : Fin 2 → K) :
    {t | w662836 c t z}.Countable := by
  obtain ⟨h1, h2⟩ := w344810 k K z S.g S.n₀ S.n₁ S.L S.s
  refine (h1.biUnion fun X _ => ((h2 X).2 (w715738 c)).biUnion (t := fun f _ => {t | Core c X (v169393 f) t}) ?_).mono ?_
  · rintro _ ⟨e, hf, rfl⟩
    rw [w736165]
    exact w175262 w032096 c hf
  · rintro t ⟨-, X, e, hf, ht⟩
    obtain ⟨j, l, l', -, -, hx⟩ := hf.x
    refine Set.mem_iUnion₂.mpr ⟨X, ⟨j, l, l', hx⟩, Set.mem_iUnion₂.mpr ⟨_, ⟨e, hf, rfl⟩, ?_⟩⟩
    rwa [w736165]

theorem v879284 (w851052 : w013036) (wl : w243578) (w032096 : v743419) (w344810 : v722125) {n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) :
    v820467 Sum.inl (v667774 (n := n) p) := by
  intro c
  by_cases h0 : (fun i => c (.inl i)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨-, C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := w851052.cur.list (∑ t, monomial (box t) (c (.inl t))) fun h => h0 (funext fun t => by
    have := w004597 (fun i => c (.inl i)) t
    rw [h] at this
    exact this.symm)
  refine (Set.countable_iUnion fun i => (w516142 w032096 w344810 c (T i).z).image (Sum.elim c)).mono ?_
  rintro y ⟨⟨-, C, -, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((w626778 _ _).trans h.1.2)
  exact Set.mem_iUnion.mpr ⟨i, y ∘ .inr, (hi _ _ (w156642 (P := Unit) w851052 wl (.const S) (.const n)) () (⟨⟩, y)).mp h,
    Sum.elim_comp_inl_inr y⟩

end

theorem w431243 (li : Lift) (w807418 : v946474) (w590779 : w515021) (ta : v732650) {S : v088177} {n n' : ℕ} {K : Type} [Field K]
    [Algebra w687479 K] [w030724 w687479 K] {p : Fin n' → MvPolynomial (Fin S.s) ℤ} {c : v810589 S n → w687479} {t : v167553 S → w687479}
    {z : Fin 2 → K} (hz : adjoin w687479 (Set.range z) = ⊤) (ht : w673959 p (w715738 c) (w088792 c)) (h : w662836 c t z) :
    ∃ σ : w687479 →+* ℂ, v667774 p (σ ∘ Sum.elim c t) := by
  obtain ⟨hm, X, e, hf, f, Q, o, rfl⟩ := h
  obtain ⟨σ, C, j, X', sp, h1, h2, hl, hs, h3, -⟩ := li K z X hz
  obtain ⟨h4, h5⟩ := h3 n _ hm
  have w911673 := w807418 Unit _ w687479 K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs _ _ _ _ _ z _ _ e hf
  have h7 := w590779 Unit _ w687479 K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs S _ rfl o
  have w376869 := (ta w687479 _ _ _ p (w715738 c) (w088792 c)).2 Unit ℂ _ _ hl.const
  obtain ⟨_, w911673, ⟨h7, w382981⟩, w376869⟩ := (w911673.and (h7.and w376869)).exists
  have w004267 : (w996675 c X e f Q).push X' σ j sp = w996675 (σ ∘ c) X' (fun w i => j (e w i)) (j ∘ f) (sp ∘ Q) := by
    unfold w996675 w194980.push
    congr 1
    funext ν w i
    obtain ⟨_, h⟩ := (w977758.v248192 hl (w683317 c ν w i) (e w)).exists
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    unfold w683317
    split_ifs <;> simp
  rw [w004267] at h7 w382981
  refine ⟨σ, w376869.mpr ht, C, h5, h4, X', fun w i => j (e w i), h1 ▸ w911673, j ∘ f, sp ∘ Q, h7, ?_⟩
  exact ((congrArg v724479 w382981).trans (w561848 _ _)).symm

theorem v960740 (sp : v234420.v602443) (en : w862621) (no : v645707) : w772140 fun k _ _ _ _ g n₀ n₁ m s r L L' L₁ X b e u =>
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k),
    (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ v673867 n₀ n₁, (c ν w).det ≠ 0) → ∃ M ≤ s * s * (L + 1) * v957260 X,
      ∃ M' ≤ s * s * (L' + 1) * v957260 X, ∃ M₁ ≤ s * s * (L₁ + 1) * v957260 X, ∃ σ σ' σ₁ f f₁ Q Q' Q₁,
        w194980.w619450 (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
          ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ := by
  intro k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, hM, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', hM', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, hM₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := v059528 sp X hf.w236986 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (v359387.v509008 h) h).1
  obtain ⟨σ₁, f₁', w747348, w583709⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (v359387.v509008 h₁) h₁).1
  have hw := (w622321 n₀ n₁).2.2.2.2
  have w570428 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : v359387 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.w253013.1 hQ (v359387.v509008 h) h
  obtain ⟨σ, e', c1, c2⟩ := (w570428 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ v673867 n₀ n₁) := v359387.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.w236986,
    hf.branch, ⟨hQ, hQ', hQ₁⟩, ⟨hf.w253013.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((w570428 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩,
    ⟨a1, w747348⟩, a2, w583709⟩

end w439130.w618655.w752228
