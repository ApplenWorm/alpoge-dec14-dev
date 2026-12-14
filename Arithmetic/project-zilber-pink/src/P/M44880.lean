import P.M10962

set_option autoImplicit false
noncomputable section
namespace w581521.w925767
open MvPolynomial Set w810138.w884170
open w810138.F hiding v556251 w989219 dim w316019 w061664 v043199
open w810138 (w478944)
open v805736.w446365 (w844588)

def w372129 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ, v827334 X θ 𝒯 → Spec X θ w060384 sp w632472 ζ →
  v347552 X θ sp w632472 → ∀ V, w810138.F.v556251 X (w357546 θ) V → (∃ c k : ℕ, ∀ S, w892880 w060384 V S → ∀ d, ∀ x ∈ S, w047238 ⊥ d (θ x) → ∃ N ≤ c * d ^ k, w632472 S N) →
    {S | w892880 w060384 V S}.Finite
theorem w477336 : Countable w340002 ∧ IsAlgClosed w340002 := ⟨((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)⟩

section
variable {A κ : Type} [Fintype κ] {X V W S : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {w060384 : Set A → Prop} {sp : A → Set A}
  {w632472 : Set A → ℕ → Prop} {ζ : ℂ} {σ : ℂ ≃+* ℂ} {p q : A} (p2 : w260135) (w042049 : w645496) (m : v827334 X θ 𝒯) (s : Spec X θ w060384 sp w632472 ζ)
include p2 w042049 m s
theorem gen {K : Subfield ℂ} (k : Countable K ∧ IsAlgClosed K) (h : w060384 S) : ∃ p ∈ S, v807956 X θ K p = S ∧ sp p = S := by
  obtain ⟨p, u, l⟩ := (p2 _ _ X θ 𝒯 m).1 S K (s.sub S h).1 (countable_coe_iff.1 k.1)
  have x := (w844588.1 (s.sub S h).1.1).1 u
  have b := ((w042049 _ _ X θ 𝒯 _ _ _ _ m s).2.1 K k.2 p x).1
  have d : sp p ⊆ S := (s.least p x).2 ⟨h, u⟩
  exact ⟨p, u, (b.trans d).antisymm l, d.antisymm (l.trans b)⟩
theorem w680848 (s2 : w061655) (w475049 : v952115) (t : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ X, w047238 (Subfield.closure (t : Set ℂ)) d (θ p) →
    ∃ x ∈ sp p, w047238 ⊥ (e * d) (θ x) := by
  refine (s2 t).imp fun e he d p x g => ?_
  obtain ⟨c₀, c : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨T, t1, t2⟩ := m.w344779 p x
  obtain ⟨y, w223984, y2, w501625⟩ := he κ _ c₀ d (map w340002.subtype (∏ i ∈ T, MvPolynomial.X i)) (div_self c) (w460264 g (w909157 c))
    (fun μ => by rw [coeff_map]; exact Subtype.prop _) (by
      simpa [v343061, Finset.prod_eq_zero_iff, c] using t2)
  obtain ⟨z, w617143, w020316, rfl⟩ := (((w475049 _ _ X θ 𝒯 m).2 c₀).2 _ (le_trans (vanishingIdeal_anti_mono (image_mono fun τ h => ⟨h.1.1, h.2⟩))
    (((p2 _ _ X θ 𝒯 m).2 (s.sub X s.top).2 w340002 w477336.2 p x).2 c₀ c).1.le)).1 y w223984 ⟨T, t1, by simpa using y2⟩
  refine ⟨z, ((w042049 _ _ X θ 𝒯 _ _ _ _ m s).2.1 w340002 w477336.2 p x).1 ⟨w617143.1, ?_⟩, w460264 w501625 (w203803 (w909157 w020316))⟩
  rintro _ ⟨k, P, a, b, rfl⟩ w
  exact w617143.2 P (Ideal.subset_span ⟨b, (w118142 (w909157 c) a).2 w⟩) k a
variable (n1 : w966260) (tr : w975152) (w595371 : w738794)
include n1 tr w595371
theorem w451076 (z : σ ζ = ζ) (h : w060384 S) : w060384 (w373349 (v089376 X θ σ) S) ∧ w810138.F.dim X (w357546 θ) (w373349 (v089376 X θ σ) S) = w810138.F.dim X (w357546 θ) S := by
  obtain ⟨p, u, e1, e2⟩ := gen p2 w042049 m s w477336 h
  obtain ⟨q, c, d⟩ := s.w670872 σ z p ((w844588.1 (s.sub S h).1.1).1 u)
  obtain ⟨-, -, -, t1, t2⟩ := (tr _ _ _ _ ((w042049 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ z).1).2 S (s.sub S h).1.1
  have w823203 : w810138.F.dim X (w357546 θ) (w373349 (v089376 X θ σ) S) = w810138.F.dim X (w357546 θ) S := congrArg sSup t2
  have w := (s.least q c.2.1).1.1
  refine ⟨(w494901 n1 (w595371 _ _ X θ 𝒯 m).1 (t1 (s.sub S h).1) (s.sub _ w).1 ?_ (by rw [d, e2, w823203])).symm ▸ w, w823203⟩
  rintro y ⟨x, a, b⟩
  exact ((w042049 _ _ X θ 𝒯 _ _ _ _ m s).2.1 w340002 w477336.2 q c.2.1).1 (w674708 c b (e1.ge a))
theorem w542958 {K : Set ℂ} (v : w810138.F.v556251 X (w704162 θ K) V) (z : ζ ∈ K) (k : ∀ y ∈ K, σ y = y) (c : v089376 X θ σ p q)
    (h : w892880 w060384 V (sp p)) : w892880 w060384 V (sp q) := by
  have w582664 : ∀ {σ : ℂ ≃+* ℂ}, (∀ y ∈ K, σ y = y) → ∀ T ⊆ V, w373349 (v089376 X θ σ) T ⊆ V := fun {σ} k T l y ⟨x, a, b⟩ =>
    (((((w042049 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 x y b).2 K k).2 V v).1.1 (l a)
  have k' : ∀ y ∈ K, σ.symm y = y := fun y a => σ.symm_apply_eq.2 (k y a).symm
  obtain ⟨w674330, w399631⟩ := w451076 p2 w042049 m s n1 tr w595371 (k ζ z) h.1.1
  rw [w494901 n1 (w595371 _ _ X θ 𝒯 m).1 (s.sub _ (s.least q c.2.1).1.1).1 (s.sub _ w674330).1
    ((s.least q c.2.1).2 ⟨w674330, p, (s.least p c.1).1.2, c⟩)
    (w399631.trans (((w042049 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 p q c).1.symm).le]
  refine ⟨⟨w674330, w582664 k _ h.1.2⟩, fun T t l y a => ?_⟩
  obtain ⟨x, b, -⟩ := s.w670872 _ (k' ζ z) y ((w844588.1 v).1 (t.2 a))
  refine ⟨x, h.2 ⟨(w451076 p2 w042049 m s n1 tr w595371 (k' ζ z) t.1).1, w582664 k' _ t.2⟩ (fun x' u => ?_) ⟨y, a, b⟩, w698871 b⟩
  obtain ⟨y', b', -⟩ := s.w670872 σ (k ζ z) x' ((w844588.1 v).1 (h.1.2 u))
  exact ⟨y', l ⟨x', u, b'⟩, w698871 b'⟩
theorem w682313 (a2 : w410957) (o : v347552 X θ sp w632472) {E : Subfield ℂ} (ce : Countable E) (z : ζ ∈ E) (v : w810138.F.v556251 X (w704162 θ E) V)
    (w : w810138.F.v556251 X (w704162 θ E) W) {c k : ℕ} (h : ∀ d, ∀ p ∈ X, w892880 w060384 V (sp p) → w047238 E d (θ p) → ∃ N ≤ c * d ^ k, w632472 (sp p) N) :
    {S | ∃ p ∈ W, (∀ c₀ c, IsAlgebraic E (v343061 θ c₀ p c)) ∧ ¬ v383889 X θ sp W p ∧ w892880 w060384 V (sp p) ∧ S = sp p}.Finite := by
  classical
  obtain ⟨C, hC⟩ := o W (w173848 (w336052 θ (subset_univ _)) w) ((k + 1 + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨D, hD⟩ := w375114 C c k
  refine ((finite_le_nat (c * D ^ k)).biUnion fun N _ => s.fin N).subset ?_
  rintro _ ⟨p, u, al, w887069, w382937, rfl⟩
  have x := (w844588.1 w).1 u
  obtain ⟨d, σ, e, d1, d2, d3⟩ := (a2 E ce).2.2 κ (θ p) (m.ne p x) al
  choose q hq dq using fun i => s.w670872 (σ i) (e i ζ z) p x
  have t := fun i => ((((w042049 _ _ X θ 𝒯 _ _ _ _ m s).2.2 _ (e i ζ z)).2 p _ (hq i)).2 E (e i)).2 W w
  have inj : ∀ i j, w478944 (θ (q i)) (θ (q j)) → i = j := fun i j a =>
    d3 i j (w864450 (w864450 (hq i).2.2 a) (w203803 (hq j).2.2))
  have : d ≤ D := hD d (not_lt.1 fun l => by
    obtain ⟨_, a, b⟩ := hC _ (c * d ^ k + 1) (Finset.univ.image q) (Nat.le_add_left 1 _) (Finset.forall_mem_image.2 fun i _ =>
      ⟨(t i).1.1 u, dq i, (h d _ (hq i).2.1 (w542958 p2 w042049 m s n1 tr w595371 v z (e i) (hq i) w382937) (w460264 (d1 i) (hq i).2.2)).imp
        fun N a => ⟨a.1.trans (Nat.le_succ _), a.2⟩⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ a => congrArg q (inj i j a)) (by
        rwa [Finset.card_image_of_injective _ fun i j a => inj i j ⟨1, one_ne_zero, by rw [a, one_smul]⟩, Finset.card_univ,
          Fintype.card_fin])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact w887069 ((t i).2 b))
  obtain ⟨N, a, b⟩ := h D p x w382937 (d2.imp fun L a => ⟨a.1, a.2.1.trans this, a.2.2⟩)
  exact mem_biUnion a ⟨w382937.1.1, b⟩
end

theorem w099484 (w109143 : w781405) (a2 : w410957) (s2 : w061655) (n1 : w966260) (tr : w975152) (w475049 : v952115) (w595371 : w738794) (w303567 : w513889) (p2 : w260135) (w042049 : w645496) (w734003 : w881752) :
    w372129 := by
  intro A κ _ X θ 𝒯 w060384 sp w632472 ζ m s o V v ⟨c, k, h⟩
  classical
  have n := (w595371 A κ X θ 𝒯 m).1
  have w645496 := w042049 _ _ X θ 𝒯 _ _ _ _ m s
  obtain ⟨r, hr⟩ := ((w303567 A κ X θ).1 V v).1
  let E₀ : Subfield ℂ := Subfield.closure ((insert ζ r : Finset ℂ) : Set ℂ)
  have : Countable E₀ := w628283 _
  let K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield
  have w219224 : Countable K ∧ IsAlgClosed K := ⟨w963267 E₀, w642057 E₀⟩
  have w568829 : (E₀ : Set ℂ) ⊆ K := fun x a => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, a⟩ : E₀))
  have v0 : w810138.F.v556251 X (w704162 θ E₀) V := w173848 (w336052 θ (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))) hr
  have z0 : ζ ∈ E₀ := Subfield.subset_closure (by simp)
  have w260135 := (p2 A κ X θ 𝒯 m).2 (s.sub X s.top).2 K w219224.2
  choose t ht using (w109143 K w219224.1).2
  let E : ℕ → Subfield ℂ := fun w => Subfield.closure ((insert ζ r ∪ Finset.univ.image (t w) : Finset ℂ) : Set ℂ)
  have e0 : ∀ w, E₀ ≤ E w := fun w => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have w654577 : ∀ w i, t w i ∈ E w := fun w i => Subfield.subset_closure (by simp)
  choose e he using w680848 p2 w042049 m s s2 w475049
  refine ((finite_Iic (w810138.F.dim X (w357546 θ) X)).biUnion fun w _ => finite_iUnion fun c₀ : κ => finite_iUnion fun j : Fin w → κ =>
    w682313 p2 w042049 m s n1 tr w595371 a2 o (E := E w) (w628283 _) (e0 w z0) (w173848 (w336052 θ (e0 w)) v0)
      (v288850 (w173848 (w336052 θ (e0 w)) v0) c₀ j (w654577 w)) (c := c * e _ ^ k) (k := k) fun d p x a g =>
        let ⟨y, w223984, y2⟩ := he _ d p x g
        (h _ a _ y w223984 y2).imp fun N b => ⟨b.1.trans_eq (by rw [mul_pow, mul_assoc]), b.2⟩).subset fun S a => ?_
  obtain ⟨p, u, e1, e2⟩ := gen p2 w042049 m s w219224 a.1.1
  have x := (w844588.1 v).1 (a.1.2 u)
  obtain ⟨c₀, hc : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨j, hj⟩ := (((w260135 p x).2 c₀ hc).2 (w810138.F.dim X (w357546 θ) S)).1 (by rw [e1])
  obtain ⟨σ, σ1, σ2⟩ := (a2 K w219224.1).1 _ (v343061 θ c₀ p ∘ j) (t _) hj (ht _)
  obtain ⟨q, w391106, -⟩ := s.w670872 σ (σ1 ζ (w568829 z0)) p x
  have lq : v807956 X θ K q = S := (((w645496.2.2 σ (σ1 ζ (w568829 z0))).2 p q w391106).2 K σ1).1.trans e1
  obtain ⟨-, x', b, w277002, w694113⟩ := w391106
  have hc' : θ q c₀ ≠ 0 := by rw [w694113]; exact mul_ne_zero w277002 ((map_ne_zero σ).2 hc)
  have w109547 : v343061 θ c₀ q ∘ j = t _ := funext fun i => by
    rw [← σ2]
    simp only [v343061, w694113, map_div₀, Function.comp_apply]
    exact mul_div_mul_left _ _ w277002
  have qs : q ∈ S := lq.le ⟨x', fun _ _ h => h⟩
  have sq : sp q = S := ((s.least q x').2 ⟨a.1.1, qs⟩).antisymm (lq.ge.trans (w645496.2.1 K w219224.2 q x').1)
  have al : ∀ c, v343061 θ c₀ q c ∈ algebraicClosure (E (w810138.F.dim X (w357546 θ) S)) ℂ := fun c =>
    w324134 (t _)
      (fun k b => w531857 (e0 _) (mem_algebraicClosure_iff.1 b)) (w654577 _) (ht _) _ fun i => by
      have := (((w260135 q x').2 c₀ hc').2 (w810138.F.dim X (w357546 θ) S + 1)).2 ⟨Fin.cons c j, by rw [Fin.comp_cons, w109547]; exact i⟩
      rw [lq] at this
      omega
  refine mem_biUnion (x := w810138.F.dim X (w357546 θ) S) ((n1 _ _ _ n).2.2.2.1 _ _ (a.1.2.trans (w844588.1 v).1)) (mem_iUnion.2 ⟨c₀,
    mem_iUnion.2 ⟨j, q, ⟨a.1.2 qs, fun i => by rw [← w109547]; exact (div_mul_cancel₀ _ hc').symm⟩, fun c₁ c => ?_, ?_,
      sq.symm ▸ a, sq.symm⟩⟩)
  · rw [show v343061 θ c₁ q c = v343061 θ c₀ q c / v343061 θ c₀ q c₁ from (div_div_div_cancel_right₀ hc' _ _).symm]
    exact mem_algebraicClosure_iff.1 (div_mem (al c) (al c₁))
  · rw [← w109547]
    subst lq
    exact w734003 A κ X θ 𝒯 w060384 sp w632472 ζ m s K w219224.1 w219224.2 V (w173848 (w336052 θ w568829) v0) q x' (w196497 n1 n w645496.1 a) c₀ j hc' (w109547 ▸ ht _)
end w581521.w925767
