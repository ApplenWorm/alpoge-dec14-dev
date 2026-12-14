import P.M38880

set_option autoImplicit false
noncomputable section
namespace w581521.w882884
open w581521.w397618 w581521.v169275 w581521.v169275.P w581521.w243304
open w581521.w397618.w534253 hiding X ext
open w572068 (w962288)
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p j N : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ β : T.G}
  {s s' : ℂˣ} {Φ Φ' : w509195 T} {x : T.X} {I : w529675 m} {τ : w213904 T} {𝓗 : Set T.G}

theorem w227194 (G : w161820 m V p) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ) ∧ T.v593690 j (y i))
    (n : w899098 m m g⁻¹ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.v593690 k (c i).1) ∧ (∃ i, c i ∉ m.v657442 V ⊤) ∧
      ∀ s Φ, w497977 s g Φ → ∑ i, Φ (c i).1 * y i = 0 := by
  obtain ⟨k, c, d, u, e⟩ := rel G (w058314 g⁻¹) (fun i => T.ρ g (y i)) (fun i => ⟨fun γ l => by
    rw [← w735624, show γ * g = g * (g⁻¹ * γ * g⁻¹⁻¹) by group, w735624,
      (a i).1 (g⁻¹ * γ * g⁻¹⁻¹) ⟨l.2, show g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ ∈ m.Γ by simpa [mul_assoc] using l.1⟩], w230087 (a i).2⟩)
    (by rwa [Subgroup.inf_relIndex_left])
  refine ⟨k, c, d, u, fun s Φ b => w766155 fun x => ?_⟩
  have := congrArg (fun f => s.1 ^ k * T.ev (g • x) f) e
  simp only [map_sum, map_mul, T.w231077, map_zero, mul_zero, Finset.mul_sum, b _ _] at this ⊢
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; exact congrArg (· * _) (d i s _)).trans this
theorem w293591.le (G : w161820 m V p) (b : w497977 s g Φ) (h : w293591 m V p Φ w) : p ^ T.n ≤ w899098 m m g⁻¹ := le_of_not_gt fun n => by
  obtain ⟨-, -, d, μ, a, h⟩ := h
  obtain ⟨k, c, e, ⟨i, u⟩, r⟩ := w227194 G μ (fun i => ⟨w154429 inf_le_left (m.w887954 (a i).1), (a i).2⟩) (by simpa using n)
  exact u (h k c e (by simp [r s Φ b]) i)
theorem w793289 (G : w161820 m V p) (n : w899098 m m g⁻¹ < 2 * p ^ T.n) {d d' e e' : ℕ} {μ μ' : (Fin T.n → Fin p) → T.R} {u u' : T.R}
    (a : ∀ i, μ i ∈ m.A V ⊤ ∧ T.v593690 d (μ i)) (a' : ∀ i, μ' i ∈ m.A V ⊤ ∧ T.v593690 d' (μ' i)) (b : u ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ))
    (b' : u' ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ)) (l : T.v593690 e u) (l' : T.v593690 e' u') (q : d' + e' = d + e) : ∃ (k : ℕ) (c c' : _ → m.A V ⊤),
      (∀ i, T.v593690 k (c i).1) ∧ (∀ i, T.v593690 k (c' i).1) ∧ ((∀ i, c i ∈ m.v657442 V ⊤) → ¬ ∀ i, c' i ∈ m.v657442 V ⊤) ∧ ∀ s Φ, w497977 s g Φ →
        T.ι u * T.ι (∑ i, Φ (c i).1 * μ i) = -(T.ι u' * T.ι (∑ i, Φ (c' i).1 * μ' i)) := by
  obtain ⟨k, c, h, ⟨i, v⟩, r⟩ := w227194 G (j := d + e) (Sum.elim (μ · * u) (μ' · * u')) (by
    rintro (i | i)
    exacts [⟨(w409063 _).mul_mem (w154429 inf_le_left (m.w887954 (a i).1)) b, w288762 (a i).2 l⟩,
      ⟨(w409063 _).mul_mem (w154429 inf_le_left (m.w887954 (a' i).1)) b', q ▸ w288762 (a' i).2 l'⟩]) (by simpa [two_mul] using n)
  refine ⟨k, c ∘ .inl, c ∘ .inr, fun _ => h _, fun _ => h _, fun y z => v (i.rec y z), fun s Φ b => eq_neg_of_add_eq_zero_left ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero T.ι, ← r s Φ b, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]; ring
theorem w678127 (u : m.v878938 V w) (v : m.v878938 V (w601501 Φ w)) {ι : Type} [Fintype ι] {μ : ι → T.R} (a : ∀ i, μ i ∈ m.A V ⊤) (c : ι → m.A V ⊤) :
    T.ι (∑ i, Φ (c i).1 * μ i) ∈ w ∧ ((∀ i, c i ∈ m.v657442 V ⊤) → w.valuation (T.ι (∑ i, Φ (c i).1 * μ i)) < 1) := by
  simp only [map_sum, map_mul T.ι]
  exact ⟨sum_mem fun i _ => mul_mem (w613064.1 (v _).1) (u ⟨_, a i⟩).1, fun h => w.valuation.map_sum_lt one_ne_zero fun i _ =>
    small (w512988.1 ((v _).2.2 (h i))) (u ⟨_, a i⟩).1⟩
theorem v224196 (G : w161820 m V p) (n : w899098 m m g⁻¹ < 2 * p ^ T.n) (b : w497977 s g Φ) (b' : w497977 s' g Φ') (h : w293591 m V p Φ w) (h' : w293591 m V p Φ' w')
    (a : f ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ)) (l : T.v593690 j f) (o : T.ι f ∈ w) (k : w'.valuation (T.ι f) < 1) : w.valuation (T.ι f) < 1 := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨u', v', d', μ', r', h'⟩ := h'
  obtain ⟨i, z⟩ := w539680 G u
  have z' : w'.valuation (T.ι (m.z i)) = 1 := u'.v791575 (a := w470140 m V i) fun y => ((u _).2.2 y).ne z
  have t := fun k => (w409063 _).pow_mem (w154429 (H := m.Γ) (A := m.Γ ⊓ w391106 g m.Γ) inf_le_left (m.w053239 i)) k
  obtain ⟨e, c, c', d1, d2, q, y⟩ := w793289 G n r r' ((w409063 _).mul_mem a (t d')) (t (d + j)) (w288762 l (w596766 i d')) (w596766 i (d + j)) (by ring)
  have s1 := h' e c' d2 (by
    have := small (small k (pow_mem (w174216 u' i) d')) (w678127 u' v' (fun i => (r i).1) c).1
    rw [← map_pow, ← map_mul T.ι, y s' Φ' b'] at this
    simpa only [Valuation.map_neg, map_mul, map_pow, z', one_pow, one_mul] using this)
  refine w891295 o fun o => q (h e c d1 ?_) s1
  have := w582571 (pow_mem (w174216 u i) (d + j)) ((w678127 u v (fun i => (r' i).1) c').2 s1)
  rw [← map_pow, ← Valuation.map_neg, ← y s Φ b] at this
  simpa only [map_mul, map_pow, z, o, one_pow, one_mul] using this
theorem w361913 (h : w962288 m.Γ 𝓗 N) (a : g ∈ 𝓗) : w899098 m m g⁻¹ < N ∧ ∀ β ∈ 𝓗, N ≤ w899098 m m g⁻¹ + w899098 m m β⁻¹ → ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ := by
  obtain ⟨h, S, n, k⟩ := h
  choose! t t1 t2 using k
  have e : ∀ a ∈ 𝓗, ∀ b ∈ 𝓗, t a = t b → a⁻¹ * b ∈ m.Γ := fun a x b y z => by
    simpa [mul_assoc, z] using mul_mem (inv_mem (t2 a x)) (t2 b y)
  let φ : ∀ β ∈ 𝓗, w153377 m.Γ (w391106 β⁻¹ m.Γ) → S := fun β b q => ⟨t (q.out * β), t1 _ (h β b _ q.out.2).1⟩
  have i : ∀ β b, Function.Injective (φ β b) := fun β b q q' z => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (show β⁻¹ * (q.out⁻¹ * q'.out : m.Γ) * β⁻¹⁻¹ ∈ m.Γ by
      simpa [mul_assoc] using e _ (h β b _ q.out.2).1 _ (h β b _ q'.out.2).1 (congrArg Subtype.val z))
  refine ⟨(Nat.card_le_card_of_injective _ (i g a)).trans_lt (by simpa using n), fun β b l => by_contra fun z => l.not_gt ?_⟩
  have := Finite.of_injective _ (i g a)
  have := Finite.of_injective _ (i β b)
  refine Nat.card_sum.symm.trans_lt ((Nat.card_le_card_of_injective _ ((i g a).sumElim (i β b) fun q q' y => z ⟨_,
    e _ (h β b _ q'.out.2).1 _ (h g a _ q.out.2).1 (congrArg Subtype.val y.symm), ?_⟩)).trans_lt (by simpa using n))
  simpa [mul_assoc] using mul_mem (inv_mem q'.out.2) q.out.2
theorem w293591.v481252 (h : w293591 m V p Φ w) (a : γ ∈ m.Γ) (e : ∀ f ∈ m.A V ⊤, T.ρ γ (Φ' f) = Φ f) : w293591 m V p Φ' (w601501 (T.ρ γ) w) := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  refine ⟨w489947 u a, fun b => ?_, d, μ, r, fun k c l y => h k c l ?_⟩
  · simpa only [w613064, w512988, e _ b.2] using v b
  · simpa only [map_sum (T.ρ γ), map_mul (T.ρ γ), e _ (c _).2, m.w887954 (r _).1 γ a] using w512988.1 y
theorem v584265 (G : w161820 m V p) (B : w962288 m.Γ 𝓗 (2 * p ^ T.n)) (a : g ∈ 𝓗) (a' : β ∈ 𝓗) (b : w497977 s g Φ) (b' : w497977 s' β Φ') (h : w293591 m V p Φ w)
    (h' : w293591 m V p Φ' w') : ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ ∧ ∀ j, ∀ f ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ), T.v593690 j f → T.ι f ∈ w →
      w'.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1 := by
  obtain ⟨γ, k, l⟩ := (w361913 B a).2 β a' (two_mul (p ^ T.n) ▸ add_le_add (h.le G b) (h'.le G b'))
  refine ⟨γ, k, l, fun j f c d o y => v224196 G (w361913 B a).1 b (w138545 b' g) h (h'.v481252 k fun f r => ?_) c d o (w512988.2 y)⟩
  rw [AlgEquiv.trans_apply, ← w735624, ← w425797 b', show β * (γ * (g⁻¹ * β)) * β⁻¹ = β * γ * g⁻¹ by group, m.w887954 r _ l]
theorem w214090 (G : w161820 m V p) (u : m.v878938 V w) (h : w.valuation (T.ι f) < 1) : ∃ c : w340002, V.valuation (c : ℂ) < 1 ∧
    T.ι (algebraMap w340002 T.R c⁻¹ * f) ∈ w ∧ f = algebraMap w340002 T.R c * (algebraMap w340002 T.R c⁻¹ * f) := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, e⟩ := G.val u (T.ι f)
  refine ⟨c, (u.w246155 c).1 (e ▸ h), ?_, ?_⟩
  · rw [map_mul, show T.ι _ = _ from map_inv₀ (T.ι.comp (algebraMap w340002 T.R)) c, inv_mul_eq_div]; exact w269440 e.le
  · by_cases z : c = 0
    · simpa [z] using e
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_one, one_mul]
theorem w239205.v989340 (G : w161820 m V p) (n : w899098 m m g⁻¹ < 2 * p ^ T.n) (b : w497977 s g Φ) (F : w239205 m V p Φ w) (h : w293591 m V p Φ w) :
    w070497 m V w (m.Γ ⊓ w391106 g m.Γ) := by
  intro γ a k
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨i, z⟩ := w539680 G u
  have z' := F.w986091 z
  let E := T.ext (T.ρ γ).toRingEquiv
  have eι : ∀ f, E (T.ι f) = T.ι (T.ρ γ f) := w584038 _
  have w456038 : ∀ j, ∀ f ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ), T.v593690 j f → T.ι f ∈ w →
      E (T.ι f) ∈ w ∧ (w.valuation (T.ι f) = 1 → w.valuation (E (T.ι f)) = 1) := fun j f c l o => by
    obtain ⟨t, e, e1, e2, w694113, w033666⟩ := w132496 G inf_le_left u c o l
    have w574061 := v482476 (w700898 u (w697864 a e1)) fun y => (k t e e1 e2 y).ne w694113
    have w727708 := w700898 u (w697864 a w033666)
    have w586233 := k _ _ w033666 (w288762 e2 l)
    simp only [map_mul (T.ρ γ), map_mul T.ι, w747653 w574061, w747653 w694113] at w727708 w586233
    exact (eι f).symm ▸ ⟨w591423 w574061 w727708, fun y => v482476 (w591423 w574061 w727708) fun q => (w586233 q).ne y⟩
  have w475049 := fun l => w456038 1 _ (w995280 b (m.w053239 l)) ((w765984 b).2 (m.w617143 l)) (F.mem l)
  let ξ := fun l => T.ι (Φ (m.z l)) * (T.ι (Φ (m.z i)))⁻¹
  haveI : Nonempty m.κ := ⟨i⟩
  obtain ⟨l, w382937⟩ := Finite.exists_max fun l => w.valuation (E (ξ l) - ξ l)
  set M := w.valuation (E (ξ l) - ξ l) with hM
  have w222759 : ∀ x y, x ∈ w → w.valuation y ≤ M → w.valuation (x * y) ≤ M := fun x y q t =>
    (map_mul _ x y).trans_le ((mul_le_mul' (w389279 q) t).trans_eq (one_mul M))
  let S : Subring T.Ω :=
    { carrier := {y | y ∈ w ∧ E y ∈ w ∧ w.valuation (E y - y) ≤ M}
      mul_mem' := fun {x y} q t => ⟨mul_mem q.1 t.1, map_mul E x y ▸ mul_mem q.2.1 t.2.1, by
        rw [map_mul E, show E x * E y - x * y = E x * (E y - y) + y * (E x - x) by ring]
        exact w.valuation.map_add_le (w222759 _ _ q.2.1 t.2.2) (w222759 _ _ t.1 q.2.2)⟩
      one_mem' := ⟨one_mem _, by simp, by simp⟩
      add_mem' := fun {x y} q t => ⟨add_mem q.1 t.1, map_add E x y ▸ add_mem q.2.1 t.2.1, by
        rw [map_add E, add_sub_add_comm]; exact w.valuation.map_add_le q.2.2 t.2.2⟩
      zero_mem' := ⟨zero_mem _, by simp, by simp⟩
      neg_mem' := fun {x} q => ⟨neg_mem q.1, map_neg E x ▸ neg_mem q.2.1, by
        rw [map_neg E, ← neg_sub', Valuation.map_neg]; exact q.2.2⟩ }
  have can : ∀ D ∈ S, w.valuation D = 1 → ∀ y, E y ∈ w → y * D ∈ S → y ∈ S := fun D q t y o e => ⟨w591423 t (mul_comm y D ▸ e.1), o, by
    rw [← w747653 t, show D * (E y - y) = (E (y * D) - y * D) - E y * (E D - D) by rw [map_mul]; ring]
    exact w.valuation.map_sub_le e.2.2 (w222759 _ _ o q.2.2)⟩
  have w718370 : ∀ f ∈ m.A V ⊤, T.ι f ∈ S := fun f q => by
    have : E (T.ι f) = T.ι f := (eι f).trans (congrArg _ (m.w887954 q γ a))
    exact ⟨(u ⟨f, q⟩).1, this.symm ▸ (u ⟨f, q⟩).1, by simp [this]⟩
  have w674330 := (w626910.1 z').2.2
  have w399631 : E (T.ι (Φ (m.z i)))⁻¹ ∈ w := map_inv₀ E _ ▸ (w626910.1 ((w475049 i).2 z')).2.2
  have w553041 : ∀ f ∈ m.A V ⊤, w731930 (T.ι.comp (Φ : T.R →+* T.R)) (T.ι (Φ (m.z i)))⁻¹ f ∈ S := m.w349825 (S := S.comap _)
    (fun c q => by rw [Subring.mem_comap, w379738 _ _ (w185959 c)]; simpa using w718370 _ (m.w320738 q)) fun l => by
      rw [Subring.mem_comap, w379738 _ _ (m.w617143 l), pow_one]
      exact ⟨mul_mem (F.mem l) w674330, map_mul E _ _ ▸ mul_mem (w475049 l).1 w399631, w382937 l⟩
  have key : ∀ j, ∀ f ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ), T.v593690 j f → T.ι f ∈ w → T.ι f ∈ S := fun j f c t o => by
    obtain ⟨e, c, c', d1, d2, q, y⟩ := w793289 G n r r c ((w409063 _).pow_mem (w154429 inf_le_left (m.w053239 i)) j) t (w596766 i j) rfl
    replace y := y s Φ b
    have w942729 : ∀ c : _ → m.A V ⊤, (∀ a, T.v593690 e (c a).1) → T.ι (∑ a, Φ (c a).1 * μ a) * (T.ι (Φ (m.z i)))⁻¹ ^ e ∈ S := fun c d => by
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun a _ => ?_
      convert mul_mem (w553041 _ (c a).2) (w718370 _ (r a).1) using 1
      rw [w379738 _ _ (d a), map_mul]; exact mul_right_comm _ _ _
    refine can _ (w942729 c d1) ?_ _ (w456038 j f ‹_› t o).1 ?_
    · rw [map_mul, v482476 (w678127 u v (fun i => (r i).1) c).1 fun x => q (h e c d1 x) (h e c' d2 ?_)]
      · simp [z']
      · simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, z, one_pow, one_mul] using w582571 o x
    · rw [← mul_assoc, y, neg_mul, mul_assoc]; exact neg_mem (mul_mem (w718370 _ (pow_mem (m.w643224 V i) j)) (w942729 c' d2))
  obtain ⟨c, c1, c2, w915672⟩ := w214090 G u (F.fr l i)
  have y := (mul_mem (key _ _ ((w409063 _).mul_mem ((w409063 _).algebraMap_mem _) (w876948 b l i).2) (w018954 _ (w876948 b l i).1) c2)
    (can _ (key 1 _ (w995280 b (m.w053239 i)) ((w765984 b).2 (m.w617143 i)) (F.mem i)) z' _ w399631 (by
      rw [inv_mul_cancel₀ (w626910.1 z').1]; exact one_mem _))).2.2
  set Y := T.ι (algebraMap w340002 T.R c⁻¹ * v694194 p Φ l i) * (T.ι (Φ (m.z i)))⁻¹ with hY
  have e : T.ι (m.z i ^ p) * ξ l = T.ι (algebraMap w340002 T.R c) * Y + T.ι (m.z l ^ p) := by
    have := (w626910.1 z').1
    rw [hY, ← mul_assoc (T.ι _) (T.ι _), ← mul_assoc (T.ι _) (T.ι _), ← map_mul T.ι (algebraMap _ _ c), ← w915672]
    simp only [map_sub, map_mul]; field_simp; ring
  have e' := congrArg E e
  simp only [map_mul E, map_add E, eι, AlgEquiv.commutes, m.w887954 (pow_mem (m.w643224 (K := ⊤) V _) p) γ a] at e'
  have M0 : M = 0 := by_contra fun q => lt_irrefl M (by
    conv_lhs => rw [hM, ← w747653 (x := T.ι (m.z i ^ p)) (by simp [z]), mul_sub, e', e, add_sub_add_right_eq_sub, ← mul_sub, map_mul]
    exact (mul_le_mul' le_rfl y).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 q) ((u.w246155 c).2 c1)))
  obtain ⟨hp, _, _, _, -, G⟩ := G
  obtain ⟨x, -⟩ := G.w344779
  refine m.w952731 (x := x) (w058314 g) inf_le_left a fun f q => .trans (congrArg _ (.symm ?_)) (T.w231077 γ f x)
  obtain ⟨e, t⟩ := G.w356739 hp q
  refine mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)) (.trans (by simp) (?_ : T.ρ γ (p ^ e * f) = _))
  rw [w415757 ((p : T.R) ^ e * f), map_sum]
  refine Finset.sum_congr rfl fun k _ => w644635 ((eι _).symm.trans (sub_eq_zero.1 (w.valuation.zero_iff.1 (le_zero_iff.1 ?_))))
  exact M0 ▸ (key k _ (m.w708764.1 (w558391.w064678 t k)).1 (w279595 _ k) (w700898 u (w558391.w064678 t k))).2.2

end w581521.w882884
