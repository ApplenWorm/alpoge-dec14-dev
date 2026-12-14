import P.M69708

noncomputable section

namespace w439130.w618655

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420 w549010 w893729.w135607.v193216
open w893729.v425721 (w691979)
open scoped Classical

namespace w111760

def w909733 (π : w478944) (y : v973332 π → ℂ) : Prop :=
  ∃ C : w523303, C.w943908 (2 * π.n) ∧ v827334 (fun t => y (.inl (.inl t))) C.z ∧ w855058 π y C

theorem v588094 (w654577 : v425721.v602443) {g s M : ℕ} (z : w189047 w687479 g s M) : (∃ Z V, w614323 Z (fun v => z.w273849 v) V) ∧
    (∃ Z V, w614323 Z (fun v => z.w468718 v) V) ∧ ∃ Z V, w614323 Z (fun v => z.v498322 v) V := by
  obtain ⟨t₁, t₂, t₃⟩ := z.v288891 w654577 (w008882 w654577 (w287711 w654577))
  have h {f} (hf : v425721.w540363 ⊤ f) := (w630316 w654577 (U := pure ()) (φ := fun _ => RingHom.id w687479) (a := Empty.elim)
    (w722995.w125895 _ (B := fun _ => w687479) fun _ => RingHom.id w687479)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) hf).exists.choose_spec
  exact ⟨h t₁, h t₂, h t₃⟩

theorem le (w875373 : v119115) (w851052 : w013036) (wl : w243578) (w344810 : v722125) (tt : w966721) (w613781 : v819083) (n₁ n₂ n₃ : ℕ → ℤ)
    (t₁ : w733139 fun g => (n₁ g : ℝ)) (t₂ : w733139 fun g => (n₂ g : ℝ)) (t₃ : w733139 fun g => (n₃ g : ℝ))
    (h : ∀ (L : Subfield ℂ) (t : ℂ), v696127 L t → ∀ (g s M N : ℕ) (C : w523303) (D : w885523 ℂ C.K g s M), D.w619450 N →
      v114827 (fun β : w267866 L t => D.w939384.v498322 (w691979 β.1)) → 0 ≤ n₁ g * v463997 (fun β : w267866 L t => D.w939384.w273849 (w691979 β.1)) +
        n₂ g * v463997 (fun β : w267866 L t => D.w939384.w468718 (w691979 β.1)) + n₃ g * v463997 fun β : w267866 L t => D.w939384.v498322 (w691979 β.1)) :
    ∃ C : w478944 → ℝ, w733139 C ∧ ∀ π, 0 < π.ε → ∀ (σ : w687479 →+* ℂ) (y : v973332 π → w687479), w909733 π (σ ∘ y) →
      ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, w614323 Z₁ (fun v => ((v114596 π).map y).w273849 v) V₁ →
        w614323 Z₂ (fun v => ((v114596 π).map y).w468718 v) V₂ → w614323 Z₃ (fun v => ((v114596 π).map y).v498322 v) V₃ →
          -(π.ε * ht (y ∘ .inl) + C π) ≤ n₁ π.g * V₁ + n₂ π.g * V₂ + n₃ π.g * V₃ := by
  obtain ⟨k, -, w161593, hp, w654577, -⟩ := w875373
  obtain ⟨tg, w482155, -, w684822, w412504, w394478⟩ := w050328 (P := w478944) .id'
  obtain ⟨d, w456816⟩ := v879284 w851052 wl (V := v973332) w482155 (fun _ => .inl) (fun _ => .inl) w855058 (w241640 w851052 wl) (w642992 w613781 w344810)
  obtain ⟨u₁, w188269, u₃⟩ := tt w478944 v973332 _ _ _ v114596 tg w684822 w412504
  have w942729 {f} (hf : w540363 v973332 f) {n : ℕ → ℤ} (t : w733139 fun g => (n g : ℝ)) : w540363 v973332 fun π τ => n π.g * f π τ :=
    w851052.trop.smul (fun _ => 1) hf (t.comp tg) (.const 1) fun π => ⟨one_ne_zero, n π.g, by simp⟩
  obtain ⟨C, w225942, hC⟩ := w851052.transfer w478944 v973332 _ _ _ ((w258960 w482155).v078602 (.fin w684822)) d w456816 _ w478944.ε
    (w851052.trop.add (w851052.trop.add (w942729 u₁ t₁) (w942729 w188269 t₂)) (w942729 u₃ t₃)) w394478
  refine ⟨C, w225942, fun π hε σ y hy Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, w512847⟩ := w693740 hp (Finset.univ.image y ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := w862626 w161593.w762185 hp E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => w512847 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => w512847 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => w512847 x (by simp [hx])
  have h1 := (hC π hε (fun L t hB x ⟨C, _, _, X, e, hf, Q, hQ⟩ => by
    obtain ⟨D, ok, e, -⟩ := hQ.w609940 hf
    obtain ⟨h₁, h₂, h₃⟩ := D.w939384.v288891 w654577 (w008882 w654577 (w287711 w654577))
    have tr := w654577.trop ℂ ⊤
    have m := (k.w246212.mean L ℂ t hB).w327158
    have w233073 := (w654577.w453110 ℂ L ℂ t hB (RingHom.id ℂ)).1 ⊤
    have e1 := m.add _ _ (w233073 _ (tr.add _ _ (tr.int _ (n₁ π.g) h₁) (tr.int _ (n₂ π.g) h₂))) (w233073 _ (tr.int _ (n₃ π.g) h₃))
    have e2 := m.add _ _ (w233073 _ (tr.int _ (n₁ π.g) h₁)) (w233073 _ (tr.int _ (n₂ π.g) h₂))
    simp only [e]
    exact (h L t hB _ _ _ _ C D ok (w233073 _ h₃)).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _
      (m.smul (n₁ π.g) _ (w233073 _ h₁)) (m.smul (n₂ π.g) _ (w233073 _ h₂)))) (m.smul (n₃ π.g) _ (w233073 _ h₃)))).symm) σ y hy E T
    fun c => w512847 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ (n₁ π.g) b₁).1 (s2 _ (n₂ π.g) b₂).1
  rw [(s1 _ _ d1 (s2 _ (n₃ π.g) b₃).1).2.1, d2, (s2 _ (n₁ π.g) b₁).2, (s2 _ (n₂ π.g) b₂).2, (s2 _ (n₃ π.g) b₃).2,
    c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

theorem v651521 (w875373 : v119115) (w851052 : w013036) (w944720 : w671344) (w596062 : w135607.w791292) (w788783 : w135607.w208598) (w899098 : w135607.v185394) (wl : w243578)
    (w344810 : v722125) (en : w862621) (li : Lift) (tt : w966721) : ∃ B : ℕ → ℕ, w733139 B ∧ ∀ (g n N s : ℕ) (A₀ ε : ℝ), 0 < ε →
      ∀ c : v520023 g n N s A₀, v426013 g (33 * N ^ 2) c.X c.b
        (ε * ht c.a + B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹)) := by
  have ⟨k, no, w161593, hp, w654577, sp⟩ := w875373
  have re := w678756 k.w482450 w161593.w308158
  have w613781 := w596270 k.w482450 w161593.w762185 re (w135442 k.w482450 w161593 re)
    (w695315 k.w482450 w161593 w161593.w801561 (w045527 w161593.poly) re)
  have w592866 := w862626 w161593.w762185 hp
  have w991681 := w346445 k.w482450 w161593.w308158 w654577.w581994
  obtain ⟨C₁, t₁, h₁⟩ := le w875373 w851052 wl w344810 tt w613781 (fun g => 4 - 5 * g) (fun g => g) (fun _ => 0)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (.const _) fun L t hB g s M N C D ok w233073 =>
      (w281695 k w944720 w654577 sp re w613781 w899098 hB ok no (w501935 k.w246212 w944720 w654577 w613781) w596062 w233073).1
  obtain ⟨C₂, t₂, h₂⟩ := le w875373 w851052 wl w344810 tt w613781 (fun g => -(2 * g + 1)) (fun g => 2 * g + 1) (fun g => 1 - g)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (by push_cast; fun_prop) fun L t hB g s M N C D ok w233073 =>
      (w281695 k w944720 w654577 sp re w613781 w899098 hB ok no (w501935 k.w246212 w944720 w654577 w613781) w596062 w233073).2
  obtain ⟨B, w144969, w734432, hB⟩ := (t₁.w534042 t₂).bound
  refine ⟨B, w144969, fun g n N s A₀ ε hε c => ?_⟩
  have hf := c.fixed
  have w379032 := w253013 hf.card
  obtain ⟨M, hM, Q, hQ⟩ := en w687479 c.K c.X s c.b hf.branch (33 * N ^ 2)
  obtain ⟨⟨_, b₁⟩, hw⟩ := v059528 sp c.X hf.w236986 hf.low.1
  have nm := w779101 w654577.w581994 w613781
  obtain ⟨σ₁, A₁, f₁, d₁⟩ := w326537 hf.branch one_pos (w379032.mono (by omega)) hQ nm b₁
  obtain ⟨σ₂, A₂, f₂, d₂⟩ := w326537 hf.branch two_pos (w379032.mono (by omega)) hQ nm (hw 2 le_rfl).choose_spec
  obtain ⟨σ₃, A₃, f₃, d₃⟩ := w326537 hf.branch (by omega) (w379032.mono (by omega)) hQ nm (hw 7 (by omega)).choose_spec
  obtain ⟨σ₄, A₄, f₄, w451989⟩ := w326537 hf.branch (by omega) (w379032.mono (by omega)) hQ nm (hw 17 (by omega)).choose_spec
  let π : w478944 := ⟨g, n, N, s, M, ε, σ₁, σ₂, σ₃, σ₄⟩
  let y : v973332 π → w687479 :=
    Sum.elim c.a (Sum.elim (fun j => (Q j).val c.X.x) (Sum.elim (Sum.elim A₁ A₂) (Sum.elim A₃ A₄)))
  obtain ⟨σ, C', j, X', w609610, hz, hx, hl, hσ, hm, -⟩ := li c.K c.C.z c.X c.C.w284285.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j c.X.x := .of_forall fun _ => hx
  obtain ⟨_, e1, e2, w694113⟩ := ((w886986 sp _ _ _ _ _ _ _ _ hl c.X (fun _ => X') _ hX hσ g 2 2 N N c.C.z s c.b c.e hf).and
    ((w436134 sp hl hσ (X := fun _ => X') hX hQ).and (w574793 hσ (X := fun _ => X') hX Q))).exists
  have hg : 2 ≤ w236986 w687479 c.K := hf.low.1.trans_eq hf.w236986.symm
  have hR : w909733 π (σ ∘ y) := ⟨C', (hm n _ (v452872 c.C.w284285)).2, (hm n _ (v452872 c.C.w284285)).1, X',
    fun w i => j (c.e w i), hz ▸ e1, fun i => w609610 (Q i), ⟨e2, fun i => (congrFun w694113 i).symm⟩,
    ⟨_, d₁.lift one_pos sp hx hl hσ hg⟩, ⟨_, d₂.lift two_pos sp hx hl hσ hg⟩, ⟨_, d₃.lift (by omega) sp hx hl hσ hg⟩,
    _, w451989.lift (by omega) sp hx hl hσ hg⟩
  obtain ⟨D, ok, e, w417174⟩ := v024065.w609940 (π := π) (y := y) hf ⟨⟨hQ, fun _ => rfl⟩, ⟨_, d₁⟩, ⟨_, d₂⟩, ⟨_, d₃⟩, _, w451989⟩
  obtain ⟨⟨Z₁, V₁, a₁⟩, ⟨Z₂, V₂, a₂⟩, Z₃, V₃, a₃⟩ := v588094 w654577 ((v114596 π).map y)
  have c1 : -(ε * ht c.a + C₁ π) ≤ (4 - 5 * g : ℤ) * V₁ + (g : ℤ) * V₂ + (0 : ℤ) * V₃ :=
    h₁ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  have c2 : -(ε * ht c.a + C₂ π) ≤ (-(2 * g + 1) : ℤ) * V₁ + (2 * g + 1 : ℤ) * V₂ + (1 - g : ℤ) * V₃ :=
    h₂ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  push_cast at c1 c2
  have hA : max (C₁ π) (C₂ π) ≤ B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (w734432 ?_)))
    have hc := hf.card
    have : s * s * (33 * N ^ 2 + 1) * v957260 c.X ≤ N * N * (33 * N ^ 2 + 1) * N := by gcongr <;> omega
    show g + n + N + s + M + sz ε⁻¹ ≤ _
    omega
  rw [e] at a₁ a₂ a₃
  rw [← w417174, show c.b = D.b from congrArg w189047.b e]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T w512847 => ?_⟩,
    ⟨_, _, Z₂, ok.w098123.1, ok.w098123.2, fun E _ _ _ T w512847 => ?_⟩, by linarith [le_max_left (C₁ π) (C₂ π)],
    by linarith [le_max_right (C₁ π) (C₂ π)], fun E _ _ _ T S y w512847 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (w991681 w687479 _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.w253013.mono (by omega)) ok.w623496 (v359387.v509008 ok.one) v))) (a₁ E T w512847).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (w991681 w687479 _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.w253013.mono (by omega)) ok.w623496 (v359387.v509008 ok.w098123) v))) (a₂ E T w512847).2
  · exact (Finset.sum_le_sum fun v w573381 => w712182 k.w482450 re w613781 w654577.w581994 w991681 sp w788783 ok _ ((w592866 E T).1 v) (hy v w573381)).trans
      ((w044013 T (a₃ E T w512847).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T w512847).2)

end w111760

theorem w479920 : w803676 := by
  intro w875373 w851052 w944720 w596062 w788783 w899098 wl w344810 en li tt ⟨c, c₀, w525304, t₀, hS⟩
  obtain ⟨B, w144969, hB⟩ := w111760.v651521 w875373 w851052 w944720 w596062 w788783 w899098 wl w344810 en li tt
  have hp := w875373.place
  have w109547 : w733139 fun p : ℕ × ℕ × w639696 => p.2.2.val⁻¹ := .w248604 (by fun_prop)
  refine ⟨fun p => c (p.1, p.2, 2, 2), fun p => c₀ (p.1, p.2, 2, 2), fun p => p.2.2.val + B (p.1 + p.2.1 +
    c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) * c (p.1, p.2.1, 2, 2) *
      (33 * c (p.1, p.2.1, 2, 2) ^ 2 + 1) * c (p.1, p.2.1, 2, 2) + sz (((((p.2.1 + 1) * (p.2.1 + 1) +
        c (p.1, p.2.1, 2, 2) : ℕ) : ℝ) * (c₀ (p.1, p.2.1, 2, 2) + 1) + 1) * p.2.2.val⁻¹)), by fun_prop, by fun_prop,
    w733139.w896357 (by fun_prop) (w144969.comp (w733139.add (by fun_prop) (w733139.w284828 (by fun_prop) w109547).size)).v508012,
    fun g n hg => ?_⟩
  obtain ⟨N, A₀, hN, h₀, hA, hS⟩ := hS g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, hN, h₀, fun ε hε => ⟨_, rfl, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  simp only [← hN, ← h₀]
  obtain ⟨L, X, s, b, e, hf, w942729⟩ := hS F K C hK
  set κ : ℝ := (((n + 1) * (n + 1) + N : ℕ) : ℝ) * (A₀ + 1) with hκ
  have w336326 : 0 ≤ κ := by positivity
  let z : v520023 g n N s A₀ := ⟨F, K, C, X, b, e, hf.top, w942729.height⟩
  have h1 := hB g n N s A₀ (ε / (κ + 1)) (by positivity) z
  rw [inv_div, div_eq_mul_inv (κ + 1)] at h1
  have h3 : 0 ≤ C.H := w552000 hp _
  have h4 := w289224 hp (w862626 w875373.val.w762185 hp) _ z.a ((A₀ + 1) * (C.H + 1)) (by
    rintro (t | t)
    · exact ((w658758 hp (fun t => C.G.coeff (box t)) t).trans (w480952 hp C box).2).trans (by nlinarith)
    · exact ((w658758 hp b t).trans w942729.height).trans (by nlinarith))
  replace h4 : ht z.a ≤ κ * (C.H + 1) := by
    rw [hκ, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    simpa using le_of_add_le_right w942729.card
  have h5 : ε / (κ + 1) * ht z.a ≤ ε * (C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h1.mono (add_le_add_left h5 _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨w942729.branch, ⟨w942729.branch.inj, w942729.ne, w942729.w050415⟩, w942729.rat.1, w942729.card⟩, w942729.height, h1, h2,
    by linarith, fun E _ _ _ T S y w512847 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y w512847 hy) (by linarith)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end w439130.w618655
