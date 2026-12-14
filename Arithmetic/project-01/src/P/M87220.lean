import P.M06740

set_option autoImplicit false
noncomputable section
namespace w803620.w603980
open IntermediateField GT w955610 w740347.w196953.J Submodule Set
variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}
  {D' : τ ⊕ κ → Derivation k R R}

theorem w596958 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (rel : w803620.w243048) (pow : w803620.w896348) (diag : w803620.w534052) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (w442252 : w387038 t D₀) (w971688 : w387038 y D) (w281695 : v775441 Ω R) (gt : w909576 Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : w220459 k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (w753228 : IsTranscendenceBasis k u) (w731930 : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : v499093 ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    (good : w767388 k t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀ ∨ p = 1 ∧ w369767 O (algebraMap Ω R (u i₀))) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (w707046 D₀ u) * w707046 D w ^ (n + 1)) ^ m) ∈ O := by
  have := w684624 k Ω
  obtain ⟨w015127, w338389⟩ := v099498 w676138 w442252.fg w753228
  obtain ⟨w601201, w665339⟩ := v099498 w676138 w971688.fg w731930
  have w271445 := (w874362 w676138 w442252 w338389).1
  have w630743 := (w874362 w676138 w971688 w665339).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R w971688.fg w281695 L _ ι P
  have w331580 := v021549.trans w442252.fg fL
  obtain ⟨E, w864189⟩ := v099498 w676138 fL (tb κ y w971688.tb)
  obtain ⟨w764856, w900527⟩ := v099498 w676138 w331580 (w398686 w442252.tb w864189.tb)
  obtain ⟨D₁, f₁⟩ := v099498 w676138 w331580 (w398686 w753228 (tb κ w w731930))
  obtain ⟨d1, d2⟩ := diag k Ω R τ κ u w w601201 w442252.fg w753228 w665339 w281695 gt O i₀ hd n L ι P
  have e := w883369 (fun _ => AlgHom.id Ω R) a φ p β (w707046 D₀ u) (w707046 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' w494166 => ?_
  obtain ⟨w726233, -, -, -, le, -⟩ := w102785 k L w331580 _ O' _ _ w494166.1
  obtain ⟨x, hx, q⟩ := good w764856 w900527 O' w726233
  have hb := w373444 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← w494166.2 0]
    simp) hβ
  have w277002 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((w414510 _ _).trans_le hb)
  have hx1 : O'.valuation (w707046 D₁ x * algebraMap Ω L p) ≤ 1 := by
    rcases hp with rfl | ⟨rfl, un⟩
    · exact ((le D₁ f₁ x).2 hx).le
    · rw [map_one, mul_one]
      exact w597286 x fun _ => Finset.prod_le_one' fun _ _ => (O'.valuation_le_one_iff _).2 (d2 un O' w494166 D₁ f₁ _ _ trivial (hx _))
  rw [(w874362 w676138 w900527 f₁).2 x, w683382 rel w442252 w864189 w900527, w857491 w971688 ι w864189] at q
  rw [w883369, w093269 _ (mul_ne_zero (pow_ne_zero _ w277002) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 w271445)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 w630743)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (mul_le_mul' (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) le_rfl).trans ?_
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_assoc, map_mul]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_of_le_one_right' hx1) m)

theorem w684590 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (w840570 : w803620.w931621) (rel : w803620.w243048) (w641148 : w803620.w710439) (pow : w803620.w896348) (w410916 : w803620.w872263) (diag : w803620.w534052)
    (wp : v959244 k) (w442252 : w387038 t D₀) (w971688 : w387038 y D) (w281695 : v775441 Ω R) (gt : w909576 Ω R) (g₀ : w909576 k Ω)
    (f' : w387038 (Sum.elim (algebraMap Ω R ∘ t) y) D') {ι' : Type} [Fintype ι'] (b' : ι' → Ω) (N : ℕ) :
    ∃ M, ∃ G ≠ 0, w161820 D' M (fun O => (ht (algebraMap Ω R ∘ b') O ^ N)⁻¹) G := by
  have := w684624 k Ω
  obtain ⟨m, m0, c, l, r, b, ψ, hψ, H⟩ := wp Ω R τ κ t y D w442252.fg w442252.tb w971688 w281695 gt
  obtain ⟨m₁, m1, s, s0, hs⟩ := (w641148 k Ω w442252.fg τ t D₀ w442252 _ (Sum.elim b b')).1 g₀
  obtain ⟨n, hn⟩ : ∃ n, c * m₁ + N ≤ (n + 1) * m := ⟨_, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m0)⟩
  obtain ⟨L, _, _, ι, P⟩ := pow.1 Ω R w971688.fg (Fin (n + 1 + 1))
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨m₁ * ((n + 1 + 1) * m), _, mul_ne_zero (pow_ne_zero m₁ ne) (pow_ne_zero ((n + 1) * m) ((map_ne_zero (algebraMap Ω R)).2 s0)), fun O w726233 => ?_⟩
  obtain ⟨β, -, w277002, eβ⟩ := w549013 (Sum.elim b b') (O.comap (algebraMap Ω R))
  have w747348 : algebraMap Ω R β ≠ 0 := (map_ne_zero _).2 w277002
  have hb : ht (algebraMap Ω R ∘ b') O ≤ O.valuation (algebraMap Ω R β) :=
    w373444 _ rfl ((w942054 (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)).trans eβ.ge)
  refine w714484 (β := algebraMap Ω R β ^ N) ?_ (pow_pos (w414510 _ _) _) ((pow_le_pow_left' hb N).trans_eq (map_pow _ _ _).symm)
  rcases w824676 k R f'.fg _ _ D' f' O w726233 with h | ⟨v, i, w573381, -⟩
  · exact w213669 h (by positivity) _
  rcases w410916 k Ω R f'.fg τ κ t v O i w442252.tb w573381 with o | ⟨u, w, i₀, hd, hd₀, w411366, w731930⟩
  · have w056132 : w927134 Ω O := ⟨w726233.1, o⟩
    refine ((w072722 rel w971688 f').2 O w056132 _ _ _).2 ?_
    have h : ∑ J, a J • ∏ i, ψ (J i) ∈ w404386 D ((n + 1 + 1) * m) 1 Ω o := sum_mem fun J _ => smul_mem _ _ (show w588642 D O _ _ 1 by
      simpa using w611169 Finset.univ (m := fun _ => m) (γ := fun _ => 1) fun i _ => hψ (J i) O w056132)
    rw [mul_assoc, mul_comm (_ ^ m₁), ← map_pow, ← map_pow, ← map_mul]
    exact (w588642.pow h m₁).smul (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (o _))
  obtain ⟨w015127, w338389⟩ := v099498 w676138 w442252.fg hd₀.1
  obtain ⟨w601201, w665339⟩ := v099498 w676138 w971688.fg w731930
  have w271445 := (w874362 w676138 w442252 w338389).1
  have w001667 : algebraMap Ω R (w707046 D₀ u) ≠ 0 := (map_ne_zero _).2 w271445
  have w630743 := (w874362 w676138 w971688 w665339).1
  have w899273 := (w102785 k Ω w442252.fg τ _ u i₀ hd₀).1
  have h2 : algebraMap Ω R β * algebraMap Ω R s / algebraMap Ω R (w707046 D₀ u) ^ m₁ ∈ O := by
    have := ((w840570 k Ω w442252.fg τ t D₀ w442252 _ w899273).2.1 u i₀ m₁ s _ hd₀ w411366).1 (hs _ w899273)
    rw [le_inv_mul_iff₀ (w414510 _ _), ← eβ, ← map_pow, ← map_mul] at this
    simpa only [map_mul, map_pow, w093269 _ (pow_ne_zero m₁ w001667)] using v888293 (algebraMap Ω R) rfl this
  have h4 : 1 / algebraMap Ω R β ∈ O := (w093269 _ w747348).2 ((map_one _).trans_le ((w017923 _ _).trans hb))
  have h1 := fun p => w596958 w676138 w102785 rel pow diag w442252 w971688 w281695 gt hd hd₀.1 w731930 P good (β := β) (p := p)
    ((w942054 (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)).trans eβ.ge)
  have e := w683382 rel w442252 w971688 f' u w
  by_cases un : w369767 O (algebraMap Ω R (u i₀))
  · have w403562 := mul_ne_zero w001667 w630743
    refine w373776 (w102785 k R f'.fg _ O _ _ hd).2.1 (e ▸ w403562) (w075181 O w747348 (by simp) w001667 w630743 (e ▸ w403562) (h1 1 (.inr ⟨rfl, un⟩)) h2 ?_ h4 hn)
    rw [e, map_one, mul_one, div_self (pow_ne_zero _ w403562)]
    exact O.one_mem
  · obtain ⟨u', p, q, h3⟩ := w444202 w676138 w102785 f' hd un n
    exact w373776 p q (w075181 O w747348 (hd.1.1.ne_zero (.inl i₀)) w001667 w630743 q (h1 _ (.inl rfl)) h2 (e ▸ h3) h4 hn)

theorem v122109 (model : w803620.w811516) (init : w803620.w230445) (w442252 : w387038 t D₀) (w971688 : w387038 y D) (w281695 : v775441 Ω R) (gt : w909576 Ω R)
    (f' : w387038 (Sum.elim (algebraMap Ω R ∘ t) y) D') : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → Ω) (e c : ℕ) (θ : R), 0 < e ∧ θ ≠ 0 ∧ range t ⊆ range b' ∧
      ∀ f ∈ insert 1 (range y), w161820 D' e (fun O => ht (algebraMap Ω R ∘ b') O ^ c) (θ * f) := by
  have := w684624 k Ω
  obtain ⟨M, x, θ, e, N, w457948⟩ := model Ω R w971688.fg κ y D w971688 gt
  obtain ⟨l, b, n, g, hg, tb, H⟩ := init k Ω R τ κ t y D w442252.fg w442252.tb w971688 w281695 gt M x θ e N w457948 1 0 (by simp) _ le_rfl
  obtain ⟨c, hc⟩ := H Unit
  have P : v499093 fun _ : Unit => AlgHom.id Ω R :=
    ⟨top_unique fun a _ => le_iSup (fun _ : Unit => (AlgHom.id Ω R).fieldRange) () (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩), by simp⟩
  have hx : ∀ j, ∃ a : Fin n → Ω, ∑ i, a i • g i = θ * x j := fun j => (mem_span_range_iff_exists_fun Ω).1 (show _ ∈ v657442 Ω g by
    rw [hg, w467740, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero, pow_one]
    exact mul_mem_mul (mem_span_singleton_self θ) (subset_span ⟨j, rfl⟩))
  choose a ha using hx
  let ε : τ ⊕ Unit × κ ≃ τ ⊕ κ := .sumCongr (.refl τ) (.uniqueProd κ Unit)
  have w001209 : w387038 (k := k) (Z t y fun _ : Unit => AlgHom.id Ω R) (D' ∘ ε) := by
    convert w854504 f' ε using 1
    ext (i | i) <;> rfl
  refine ⟨Fin l ⊕ Fin M × Fin n, inferInstance, Sum.elim b fun p => a p.1 p.2, e, c + 1, θ, w457948.pos, w457948.ne,
    tb.trans (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩), fun f hf O w726233 => ?_⟩
  obtain ⟨j, rfl⟩ := w457948.mem hf
  rw [← ha]
  refine sum_mem (S := w404386 D' e _ k w726233.2) fun i _ => ?_
  have h := w909141 ε (hc R _ P (fun _ => i) _ w001209 O w726233)
  simp only [mul_one, add_zero, Finset.univ_unique, Finset.prod_singleton, AlgHom.id_apply] at h
  rw [Algebra.smul_def]
  refine h.smul ((mul_le_mul' ?_ (pow_le_pow_left' (w942054 ?_) c)).trans_eq (pow_succ' _ _).symm)
  · exact w647261 (algebraMap Ω R ∘ Sum.elim b fun p : Fin M × Fin n => a p.1 p.2) O (.inr (j, i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

theorem w636031 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (w840570 : w803620.w931621) (rel : w803620.w243048) (w641148 : w803620.w710439) (pow : w803620.w896348) (w410916 : w803620.w872263)
    (model : w803620.w811516) (init : w803620.w230445) (diag : w803620.w534052) : w803620.w066221 := by
  intro k _ _ wp Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D fg tb w971688 w281695 gt g₀
  obtain ⟨D₀, w442252⟩ := v099498 w676138 fg tb
  obtain ⟨D', f'⟩ := v099498 w676138 (v021549.trans fg w971688.fg) (w398686 tb w971688.tb)
  obtain ⟨ι', _, b', e, c, θ, e0, t0, sub, hθ⟩ := v122109 model init w442252 w971688 w281695 gt f'
  obtain ⟨M, G, w400965, hG⟩ := w684590 w676138 w102785 w824676 w840570 rel w641148 pow w410916 diag wp w442252 w971688 w281695 gt g₀ f' b' (c + 1)
  refine (w641148 k R f'.fg _ _ D' f' _ _).2 f'.tb.isAlgebraic_field (M + e) (Nat.add_pos_right _ e0) _ (mul_ne_zero w400965 t0) fun O w726233 => ?_
  obtain ⟨β, mem, -, eβ⟩ := w549013 (Sum.elim (algebraMap Ω R ∘ t) y) O
  refine w714484 ?_ (w414510 _ _) eβ.ge
  have h : ∀ a, O.valuation a ≤ ht (algebraMap Ω R ∘ b') O → ∀ f ∈ insert 1 (range y), w588642 D' O (M + e) (G * θ * (a * f)) 1 := fun a p f q => by
    rw [show G * θ * (a * f) = a * (G * (θ * f)) by ring]
    refine ((hG O w726233).mul (hθ f q O w726233)).smul ((mul_le_mul' p le_rfl).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ', inv_mul_cancel₀ (pow_pos (w414510 _ _) _).ne']
  have o := (map_one O.valuation).trans_le (w017923 (algebraMap Ω R ∘ b') O)
  rcases mem with rfl | ⟨i | i, rfl⟩
  · simpa only [mul_one] using h 1 o 1 (.inl rfl)
  · obtain ⟨j, hj⟩ := sub ⟨i, rfl⟩
    simpa only [mul_one, Function.comp, hj, Sum.elim_inl] using h _ (w647261 _ O j) 1 (.inl rfl)
  · simpa only [one_mul, Sum.elim_inr] using h 1 o _ (.inr ⟨i, rfl⟩)
end w803620.w603980
