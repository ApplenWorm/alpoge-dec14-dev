import P.M61470
import P.M26354
set_option autoImplicit false

noncomputable section
namespace w258468.w379224.C
open IntermediateField Set Module Submodule w258468.C
open w803620 (w387038 v021549 w588642 w345036 w927134 w220459 w369767 w194778 ht v657442 v163401)
open w848704 (w687479)
theorem v537254 (w489854 : w032523) (w072863 : w981201) (w562521 : w786125) (w270796 : w692986) (w621878 : w031809) (w676138 : w803620.w846000) (w072722 : w803620.w243048) {k L S M S' σ τ : Type} [Field k] [Algebra w687479 k]
    [Field L] [Field S] [Field M] [Field S'] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra S S'] [Algebra k S']
    [IsScalarTower k S S'] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {O : ValuationSubring L} {φ : O →+* S} {O' : ValuationSubring M}
    {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X') (w592866 : Function.Surjective φ') (l : IsLocalHom φ')
    (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S} {Δ : τ → Derivation k S S} (f : w387038 (k := k) u E) (f' : w387038 (k := k) v Δ)
    (p : w369767 O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (v (ε j))) {R : ℕ → Submodule k L} (hR : ∀ a, ∀ g ∈ R a, u i ^ a * g ∈ O)
    (cn : ∀ (y : M) D, adjoin L {y} = ⊤ → w387038 (k := k) (Option.elim · y (algebraMap L M ∘ u)) D → ∃ 𝒱 I, (∀ U ∈ insert I 𝒱, w380270 D (y ^ 2)⁻¹ U) ∧
      w369767 I y⁻¹ ∧ ∀ c f, f ∈ span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap L M g * y ^ a} ↔ Le 𝒱 I y c f)
    {ι κ : Type} [Finite ι] [Finite κ] {b : ι → S} {g : κ → S} {w m : ℕ} (w579066 : 0 < w) (m0 : 0 < m) (fg : v021549 w687479 k) (w277002 : b ≠ 0)
    (hb : ∀ j, b j ∈ v163401 φ ((u i ^ w * ·) '' R w) ∧ w345036 Δ w (b j)) (g1 : w194778 k (range b))
    (hc : ∃ c ≠ 0, c ∈ v163401 φ ((u i ^ (w + 1) * ·) '' R (w + 1))) (hg : ∀ j, g j ∈ w608293 Δ (w841755 Δ w b) m) :
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ v657442 k g ^ J, c * p ∈ v163401 φ ((u i ^ (a + m * J) * ·) '' R (a + m * J)) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap w687479 k).injective
  let _ : Algebra w687479 M := ((algebraMap k M).comp (algebraMap w687479 k)).toAlgebra
  let _ : Algebra w687479 S' := ((algebraMap k S').comp (algebraMap w687479 k)).toAlgebra
  have : IsScalarTower w687479 k M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower w687479 k S' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := v795964 fg
  obtain ⟨D, D', u', E', Δ', ε', d, d', e', δ', w269440, hu, r, w571971⟩ := w281695 c up x w676138 w072722 fg hs l t a t' a' ε f f' p h
  obtain ⟨𝒱, I, n1, w570428, w074350⟩ := cn _ D (v081207 t a ((map_ne_zero _).1 p.1)).2 d
  have w214124 : X' ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have w744651 := inv_ne_zero (pow_ne_zero 2 w214124)
  have o : 1 ≤ I.valuation (algebraMap L M (u i) * X) := by
    have := w570428.2.1.le
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 fun e => w570428.1 (by rw [e, inv_zero]))] at this
  have lv : ∀ a, ∀ r ∈ v163401 φ ((u i ^ a * ·) '' R a), ∃ f, Le 𝒱 I (algebraMap L M (u i) * X) a f ∧ rel φ' f (algebraMap S S' r * X' ^ a) := fun a r q => by
    obtain ⟨_, ⟨g, q, rfl⟩, q'⟩ := w943880.1 q
    exact ⟨_, (w074350 a _).1 (subset_span ⟨a, le_rfl, g, q, rfl⟩), v454453 up x q'⟩
  have w292559 : ∀ a, ∀ U ∈ insert I 𝒱, algebraMap k M a ∈ U := fun a U q => (n1 U q).1.2 a
  obtain ⟨c₀, c0, hc⟩ := hc
  obtain ⟨N, y, w156992⟩ := w270796 k S' d'.fg _ _ D' d' ι κ _ _ _ m (w562521 k S' d'.fg _ _ D' d' ι κ _ _ _ m m0 w744651
    ((w621878 k S S' τ v Δ X' D' f' a' d' w w579066).2 ι κ b g m m0 w277002 (fun j => (hb j).2) hg))
  have w582664 : ∀ c r, (∃ f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r) →
      r ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r} := fun c r h => Subfield.subset_closure (by exact ⟨c, h⟩)
  have w983202 := gen t' a' w277002 g1 c0 (fun a => w582664 0 _ ⟨_, ⟨fun U q => w292559 a U (Or.inr q), by
    rw [pow_zero]; exact (I.valuation_le_one_iff _).2 (w292559 a I (Or.inl rfl))⟩, v015092 c up a⟩) (fun j => w582664 w _ (lv w _ (hb j).1)) (w582664 _ _ (lv _ _ hc))
  obtain ⟨e, q, ρ, z, rfl, w873201, w087246, w105579⟩ := den (x := y) l o fun j => w983202 _
  have θ : rel φ' (u' (.inr (some i)) * (algebraMap L M (u i) * ((algebraMap L M (u i) * X) ^ 2)⁻¹)) (X' ^ 2)⁻¹ := by
    have := p.1
    have := x.v164908 w214124
    convert (x.pow 2).v308409 l (pow_ne_zero 2 w214124) using 1
    rw [hu]
    field_simp
  obtain ⟨Ψ, ac, ψ⟩ := w489854 M S' _ _ O' φ' u' _ E' ε' _ Δ' w592866 l (fun a => v015092 c up (algebraMap w687479 k a)) e' w269440 (by rw [hu]; exact p) r δ' 𝒱 I _ _ θ.1
    k (Fin N) z (fun U q => w571971 U _ (n1 U q).1 (n1 U q).2) w570428 (θ.2.trans_ne w744651) (range_subset_iff.2 fun a => w943880.2 ⟨_, w292559 a, v015092 c up a⟩)
  rw [θ.2] at ac
  obtain ⟨δ, w731930⟩ := w072863 k S' S' _ Empty _ _ Empty.elim _ D' Δ' hs d' δ' N (φ' ∘ z) Ψ ι κ _ 1 _ _ m w 0 1 ac w744651 w156992 (fun j => by
    obtain ⟨f, q, q'⟩ := lv w _ (hb j).1
    refine (ψ w 0).ge (w943880.2 ⟨f, And.intro (fun U n => ?_) ?_, q'⟩)
    · rw [pow_zero]; exact (U.valuation_le_one_iff _).2 (q.1 U n)
    · rw [pow_zero, mul_one]; exact q.2) ⟨by simp, fun γ _ => by simpa using ac.one.1⟩
  have h1 : ∀ U : ValuationSubring M, U.valuation 1 ≤ ht (fun i => (z i : M)) U ^ δ := fun U => by
    rw [map_one]
    exact one_le_pow_of_one_le' (le_max_left _ _) δ
  obtain ⟨Q, w456038, -⟩ := w455305 c up x hR ((w074350 _ _).2 (w105579 0 δ 1 (fun U _ => h1 U) (by rw [pow_zero, one_mul]; exact h1 I)))
  rw [mul_one] at w456038
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 fun n => pow_ne_zero δ w873201 (((w087246.pow δ).w145165 w456038).trans (by rw [n, map_zero])),
    Q.natDegree, fun J π n => ?_⟩
  have w475049 := w731930 J (algebraMap S S' π * (X' ^ m) ^ J) (by rw [one_mul J]; exact w857491 (X' ^ m) n)
  simp only [one_pow, one_mul] at w475049
  obtain ⟨F, w303567, w824431⟩ := w943880.1 ((ψ _ δ).le w475049)
  obtain ⟨P, w353047, w629055⟩ := w455305 c up x hR ((w074350 _ _).2 (w105579 _ δ F w303567.1 w303567.2))
  obtain ⟨G, w839076, w670006⟩ := w629055 (Q.natDegree + m * J)
  rw [top t' (p := π) (m := m) (J := J) (w353047.w145165 (w456038.mul w824431))]
  exact w943880.2 ⟨_, ⟨G, w839076, rfl⟩, w670006⟩

theorem ext (w571549 : w258468.C.w931128) (w993186 : w258468.C.w867926) (w489854 : w258468.C.w032523) (w072863 : w258468.C.w981201) (w562521 : w258468.C.w786125) (w270796 : w258468.C.w692986) (w621878 : w258468.C.w031809)
    (w676138 : w803620.w846000) (w072722 : w803620.w243048) (w269440 : w803620.w866873) : w258468.C.w745613 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ w592866 l c f d p h f' μ ι κ _ _ b g w w579066 m m0 fg z w277002 hb g1 hc hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap w687479 k).injective
  obtain ⟨O', φ', w924599, l', -, un, x, up⟩ := w571549 L S O φ w592866 l
  obtain ⟨_, t, a⟩ := w785338 k L
  obtain ⟨_, t', a'⟩ := w785338 k S
  exact v537254 w489854 w072863 w562521 w270796 w621878 w676138 w072722 c (fun f r q => by obtain ⟨h, rfl⟩ := q; exact up ⟨f, h⟩) x w924599 l' t a t' a' ε f f' (un _ p) h (R := w608293 E μ)
    (fun a g q => v675756 w269440 f d p z (fun g n r _ => by exact n O r _ p) q) (fun y D s s' => w993186 k L (RatFunc L) σ u E y D f s s' μ) w579066 m0 fg w277002 hb g1 hc hg
end w258468.w379224.C
