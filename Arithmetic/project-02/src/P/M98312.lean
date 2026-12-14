import P.M62302
import P.M21272
import P.M64501

noncomputable section
namespace w439130.v240138.w691352
open w563048.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] {g m N : ℕ}

variable (g N) in
def w310941 (T : Set (v214822 m)) (G : k[X][Y]) (a b : Fin m → k) : Prop := ∀ (M : Type) [Field M] [Algebra k M] [w523590 k M]
  (P : Fin m → v921748 k M) (x y : M), w236986 k M = g → Function.Injective P → w887255 N P x y G a b →
    ∃ σ ∈ T, σ.v753664 k (Set.range fun j => (P j).1.valuationSubring)

variable (h : w460123)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem v973109 (A : Subring K) (ψ : A →+* k) : ∃ (W : ValuationSubring K) (e : A ≤ W.toSubring) (ψ' : W →+* k),
    (∀ a : A, ψ' ⟨a, e a.2⟩ = ψ a) ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := by
  obtain ⟨W, e, ψ', h1, h2⟩ := (h.w952221 K).1 A k ψ
  have u : ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := fun σ s => by
    rw [← h1, Ne, h2, not_lt] at s
    rw [← W.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ s
  refine ⟨W, e, ψ', h1, fun q => ?_, u⟩
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem W _) (by simpa using u q.den (by simp))

variable {L M : Type} [Field L] [Algebra K L] [w523590 K L] [Field M] [Algebra k M] [w523590 k M] {x y : L} {x' y' : M}
  {P : Fin m → v921748 k M}

theorem reduce {A : Subring K} {ψ : A →+* k} (hψ : Function.Surjective ψ) {G : A[X][Y]} (w097175 : G.Monic)
    (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (root : aevalAeval x y (G.map (mapRingHom A.subtype)) = 0)
    {a b : Fin m → k} (μ : w887255 N P x' y' (G.map (mapRingHom ψ)) a b) : w236986 k M ≤ w236986 K L ∧
    G.natDegree = finrank K⟮x⟯ L ∧ ∃ (W : ValuationSubring K) (V : v005280 L W) (e : ResidueField W ≃+* k)
    (e' : V.v760515 ≃+* M),
    A ≤ W.toSubring ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ (∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W) ∧ w037300 W x = {V} ∧
    (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧ ∀ c : A,
      e' (V.v040221 (x - algebraMap K L c)) = x' - algebraMap k M (ψ c) ∧
      e' (V.v040221 (y - algebraMap K L c)) = y' - algebraMap k M (ψ c) := by
  obtain ⟨W, le, ψ', h1, hq, u⟩ := v973109 h A ψ
  let i : A →+* W := A.subtype.codRestrict W fun a => le a.2
  have c : ψ'.comp i = ψ := RingHom.ext h1
  have dg : (G.map (mapRingHom i)).natDegree = G.natDegree := w097175.natDegree_map _
  obtain ⟨r, V, e, e', hV, hy, ex, w445233, he, w681963, hd⟩ := h.reduce K L W hq k M ψ' x y (G.map (mapRingHom i)) x' y'
    (.of_comp (g := i) (by rw [← c] at hψ; exact hψ)) tr (w097175.map _) top
    (by rw [w240831, w598604]; rw [w240831] at root; exact root) μ.tr μ.top
    (by rw [dg, ← μ.degree, w097175.natDegree_map])
    (by rw [w240831, w598604, RingHom.comp_assoc, c, ← w240831]; exact μ.root)
  have hx : x ∈ V.V := (show V ∈ w037300 W x by simp [hV]).1
  refine ⟨r, dg ▸ hd, W, V, e, e', le, hq, u, hV, w681963, fun t => ?_⟩
  have m : algebraMap K L t ∈ V.V := (V.above _).2 (le t.2)
  have : e' (V.v040221 (algebraMap K L t)) = algebraMap k M (ψ t) := by
    rw [← h1, ← he, ← w681963, ← V.w369072]
  rw [V.w286203 hx m, V.w286203 hy m, map_sub, map_sub, ex, w445233, this]
  exact ⟨rfl, rfl⟩

omit [IsAlgClosed k] [CharZero k] [w523590 k M] in
theorem v638967 {W : ValuationSubring K} (hq : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f) {V : v005280 L W}
    (hV : w037300 W f = {V}) (e : ResidueField W ≃+* k) (e' : V.v760515 ≃+* M)
    (he : ∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) (Q : Fin m → v921748 K L) (u v : Fin m → L)
    (hu : ∀ j, u j ∈ v807956 W f (w404988 W (Q j)) ∧ (Q j).1 (u j) < 1)
    (w573381 : ∀ j, v j ∈ v807956 W f (w404988 W (Q j)) ∧ (Q j).1 (v j) < 1)
    (hP : ∀ j (P' : v921748 k M), P'.1 (e' (V.v040221 (u j))) < 1 → P'.1 (e' (V.v040221 (v j))) < 1 → P' = P j)
    (O : ValuationSubring M) : O ∈ Set.range (fun j => (P j).1.valuationSubring) ↔ O.comap e'.toRingHom ∈
      {O | ∃ j P, O = P.1.valuationSubring ∧ v782116.v807956 ⟨V, P⟩ f = v807956 W f (w404988 W (Q j))} := by
  obtain ⟨-, -, -, b, s⟩ := h.basic K L W hq
  have small : ∀ j p z, v782116.v807956 ⟨V, p⟩ f = v807956 W f (w404988 W (Q j)) → z ∈ v807956 W f (w404988 W (Q j)) ∧ (Q j).1 z < 1 →
      (w202359 e e' he p).1 (e' (V.v040221 z)) < 1 := fun j p z l hz => by
    rw [w209834]
    refine (((b ⟨V, p⟩).2 z).2.2.1 ((((h.w868155 K L W hq f tr _ (s (Q j)).1).2.2.2.2.2.2.2.1 _ (b _).1).1 l.symm z
      hz.1).2 (((s (Q j)).2 z).2.2.2 ⟨hz.2.le, ?_⟩))).2
    rw [((Q j).w406644 hz.2.le).2 hz.2]; simp
  have key : ∀ j p, v782116.v807956 ⟨V, p⟩ f = v807956 W f (w404988 W (Q j)) → ∀ z, (P j).1 (e' z) = p.1 z := fun j p l z => by
    rw [← hP j _ (small j p _ l (hu j)) (small j p _ l (w573381 j)), w209834]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨V', p⟩, m, l⟩ := (h.w354023 K L W hq f tr _ (s (Q j)).1 ((s (Q j)).2 f).1).1
    obtain rfl : V' = V := by simpa [hV] using m
    exact ⟨j, p, SetLike.ext fun z => by rw [Valuation.mem_valuationSubring_iff, ← key j p l]; rfl, l⟩
  · rintro ⟨j, p, eq, l⟩
    refine ⟨j, SetLike.ext fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e'.surjective z
    rw [Valuation.mem_valuationSubring_iff, key j p l, ← Valuation.mem_valuationSubring_iff, ← eq]; rfl

theorem v275329 (Δ : w194980 K L m) (hΔ : ∀ b, ∀ c ∈ Δ.w961102 b, c.w755449 ⊤) :
    ∃ s : Finset K, ∀ R : Subring K, ↑s ⊆ (R : Set K) → ∀ b, ∀ c ∈ Δ.w961102 b, c.w755449 R := by
  have : ∀ c : w289150 K L m, ∃ s : Finset K, c.w755449 ⊤ → ∀ R : Subring K, ↑s ⊆ (R : Set K) → c.w755449 R := by
    intro c
    by_cases hc : c.w755449 ⊤
    · obtain ⟨α, hα, β, hβ, e⟩ := hc
      obtain ⟨s, -, hs⟩ := (h.w946033 K L).1 _ α ⊤ hα
      obtain ⟨t, -, ht⟩ := (h.w946033 K L).1 _ β ⊤ hβ
      exact ⟨s ∪ t, fun _ R hR => ⟨α, hs R (.trans (by simp) hR), β, ht R (.trans (by simp) hR), e⟩⟩
    · exact ⟨∅, fun a => (hc a).elim⟩
  choose s hs using this
  refine ⟨Finset.univ.biUnion fun b => (Δ.w961102 b).biUnion s, fun R hR b c hc =>
    hs c (hΔ b c hc) R fun t ht => hR ?_⟩
  simpa only [Finset.mem_coe, Finset.mem_biUnion] using ⟨b, Finset.mem_univ _, c, hc, ht⟩

theorem w021884 (hg : 2 < 2 * g + m) (A : Subring K) [Algebra.IsAlgebraic A K] {G : A[X][Y]} (w097175 : G.Monic)
    {a b : Fin m → A} (hab : ∀ j, G.evalEval (a j) (b j) = 0) : ∃ (σ : A) (T : Set (v214822 m)), σ ≠ 0 ∧ T.Finite ∧
    ∀ ψ : A →+* k, Function.Surjective ψ → ψ σ ≠ 0 → w310941 g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : ∀ ψ : A →+* k, Function.Surjective ψ → w310941 g N ∅ (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b)
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ s _ => z ψ s⟩
  simp only [w310941, not_forall] at z
  obtain ⟨w652736, s₀, M₀, _, _, _, P₀, x₀, y₀, rfl, i₀, μ₀, -⟩ := z
  have := w275895 μ₀.tr
  obtain ⟨L, _, _, _, x, y, tr, top, root⟩ := w693740 (G.map (mapRingHom A.subtype))
    (by rw [w097175.natDegree_map, ← w097175.natDegree_map (mapRingHom w652736), μ₀.degree]; exact finrank_pos)
  obtain ⟨le, hd, -⟩ := reduce h s₀ w097175 tr top root μ₀
  choose Q hx hy using fun j => v950857 (a := (a j : K)) (b := (b j : K)) top tr (w097175.map _)
    (by rw [w097175.natDegree_map, hd]) root
    ((map_mapRingHom_evalEval A.subtype G _ _).trans (by rw [hab j, map_zero]))
  have inj : Function.Injective Q := fun j j' e => i₀ <| (μ₀.point j' _).2 <| by
    have e1 : a j' = a j := Subtype.ext (w820652 (Q j') (hx j') (e ▸ hx j))
    have e2 : b j' = b j := Subtype.ext (w820652 (Q j') (hy j') (e ▸ hy j))
    simpa only [Function.comp, e1, e2] using (μ₀.point j _).1 rfl
  have := w275895 tr
  obtain ⟨d, d1⟩ := w917704 tr
  have d0 : d ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨Δ, good⟩ := h.w664530 K L ⊤ (fun _ => trivial) m Q d inj (by omega) d0
  obtain ⟨s, hs⟩ := v275329 h Δ (h.w809924 K L ⊤ (fun _ => trivial) m Q d 16 Δ _ d0 good).1
  obtain ⟨B, j, hj, rfl, sub⟩ := h.w233336 K L m Q d Δ s inj (by omega) d0 good
  have F := w049104 A
  obtain ⟨σ, w499361, w118748, H⟩ := (F.v449027 B.ρ j).and <| (F.w402030 h good.tr tr).and <|
    (eventually_all.2 fun i => F.v807956 h good.tr (Q i) (hx i).le).and
      (eventually_all.2 fun i => F.v807956 h good.tr (Q i) (hy i).le)
  refine ⟨⟨σ, w499361⟩, {⟨K, L, Q, d, d0, B, j, hj⟩}, fun e => w118748 (congrArg Subtype.val e), Set.finite_singleton _,
    fun ψ w151122 w186996 M _ _ _ P x' y' _ _ μ => ⟨_, rfl, ?_⟩⟩
  obtain ⟨-, -, W, V, e, e', le, hq, u, hV, he, r⟩ := reduce h w151122 w097175 tr top root μ
  obtain ⟨h1, h2, h3, h4⟩ := H W le hq (u _ w186996)
  have hf : w037300 W (B.Δ j).f = {V} :=
    (Set.Nonempty.subset_singleton_iff (h.closure K L W hq _ good.tr).2.1).1 (hV ▸ h2)
  obtain ⟨Φ⟩ := (h.w809924 K L W hq m Q d 16 _ _ d0 (B.good j hj)).2 h1 (hs _ sub) V hf
  refine v412612 e e' he Φ (v638967 h hq good.tr hf e e' he Q _ _ (fun i => ⟨h3 i, hx i⟩) (fun i => ⟨h4 i, hy i⟩)
    fun i P' p q => (μ.point i P').2 ?_)
  rw [(r _).1] at p
  rw [(r _).2] at q
  exact ⟨p, q⟩

end w439130.v240138.w691352
