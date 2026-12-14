import P.M92710
import P.M22239

noncomputable section

namespace w439130.w618655

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420 w549010
open w893729.v425721 (v887172)
open scoped Classical

namespace w079368

structure w478944 where
  (g n n₀ n₁ N s M : ℕ)

instance : v074912 w478944 := ⟨fun π => π.g + π.n + π.n₀ + π.n₁ + π.N + π.s + π.M⟩

theorem w050328 {P : Type} [v074912 P] {ρ : P → w478944} (h : w733139 ρ) : (w733139 fun π => (ρ π).g) ∧ (w733139 fun π => (ρ π).n) ∧
    (w733139 fun π => (ρ π).n₀) ∧ (w733139 fun π => (ρ π).n₁) ∧ (w733139 fun π => (ρ π).N) ∧ (w733139 fun π => (ρ π).s) ∧
    w733139 fun π => (ρ π).M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.w614719 fun π => by simp only [sz, id]; omega

theorem w389019 {n₀ n₁ : ℕ} (w : v673867 n₀ n₁) : w.1 ≤ 2 * n₀ + n₁ + 2 := by
  have := w.2
  simp only [v673867, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem w577522 {P : Type} [v074912 P] (n₀ n₁ : P → ℕ) : w133511 fun π => v673867 (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (w733139.const 5).v558824 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_five⟩

theorem w873998 {P : Type} [v074912 P] {n₀ n₁ : P → ℕ} (h₀ : w733139 n₀) (h₁ : w733139 n₁)
    (w : ∀ π, v673867 (n₀ π) (n₁ π)) : w733139 fun π => (w π).1 :=
  w733139.v558824 (g := fun π => 2 * n₀ π + n₁ π + 2) (by fun_prop) fun π => w389019 (w π)

theorem w314892 {P : Type} [v074912 P] {g n₀ n₁ : P → ℕ} (hg : w733139 g) (h₀ : w733139 n₀) (h₁ : w733139 n₁) :
    w133511 fun π => w710469 (g π) (n₀ π) (n₁ π) := by
  refine (w577522 n₀ n₁).v754757 (.fin ?_)
  have := w873998 (P := Σ π, v673867 (n₀ π) (n₁ π)) (h₀.comp (.v754757 .id')) (h₁.comp (.v754757 .id')) fun p => p.2
  exact ((w733139.const 2).mul this).v121055.mul (hg.comp (.v754757 .id')).v121055

abbrev v973332 (π : w478944) : Type := Box π.n ⊕ Fin π.s ⊕ Fin π.M ⊕ w710469 π.g π.n₀ π.n₁ × Fin π.M

def v024065 (π : w478944) {k K : Type} [Field k] [Field K] [Algebra k K] (y : v973332 π → k) (X : Frame k K)
    (f : w710469 π.g π.n₀ π.n₁ → K) : Prop := w850173 π.N X (fun i => y (.inr (.inl i))) ∧ ∃ Q,
  w405182 X (fun i => y (.inr (.inl i))) π.N (fun j => y (.inr (.inr (.inl j)))) Q ∧
    ∀ t, y (.inr (.inr (.inr t))) = (Q t.2).val (f t.1)

def w855058 (π : w478944) (y : v973332 π → ℂ) (C : w523303) : Prop := ∃ X e,
  v414455 π.g π.n₀ π.n₁ π.N π.N C.z X (fun i => y (.inr (.inl i))) e ∧ v024065 π y X fun j => e j.1 j.2

theorem w241640 (w851052 : w013036) (wl : w243578) (Γ : w289150) (ρ : Γ.P → w478944) (y : ∀ π, Γ.X π → v973332 (ρ π) → ℂ) (C)
    (h : w733139 ρ) (hy : w431947 Γ (fun π => v973332 (ρ π)) y) (hC : w628217 Γ C) :
    v282432 Γ fun π x => w855058 (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, h₀, h₁, hN, hs, hM⟩ := w050328 h
  refine wl.w862677 (R := fun π x X f => v024065 (ρ π) (y π x) X f) hC hs (v121055 hy fun _ i => .inr (.inl i)) hg h₀ h₁ hN
    fun Γ' τ X e hX he _ => ?_
  have p : w544233 Γ' (τ.v539520 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.w050328, v121055 (hy.pull τ) fun _ i => .inr (.inl i)⟩
  refine w851052.defs.and (wl.exact p (hN.comp τ.w050328)) (w851052.pl.ex p.cur (.fin (hM.comp τ.w050328)) fun Γ'' υ Q hQ => ?_)
  have t := τ.w050328.comp υ.w050328
  have hy' := (hy.pull τ).pull υ
  exact w851052.defs.and (w620132 w851052 wl (pull p υ) (hN.comp t) (hM.comp t) (v121055 hy' fun _ j => .inr (.inr (.inl j))) hQ)
    (w650036 w851052 (p.cur.pull υ) (w314892 (hg.comp t) (h₀.comp t) (h₁.comp t)) (.fin (hM.comp t))
      (v121055 hy' fun _ j => .inr (.inr (.inr j))) hQ (he.pull υ))

theorem w642992 (w344810 : v722125) (π : w478944) (C : w523303) : v820467 .inl fun y => w855058 π y C := fun c => by
  obtain ⟨r1, r2⟩ := w344810 ℂ C.K C.z π.g π.n₀ π.n₁ π.N π.s
  refine (r1.biUnion fun X _ => (r2 X).1.biUnion fun b _ => ((r2 X).2 b).biUnion fun f _ =>
    (v280154 (w623496 X b π.N) π.M).image fun Q => (Sum.elim c (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
      fun t => (Q t.2).val (f t.1))) : v973332 π → ℂ)).mono ?_
  rintro y ⟨⟨X, e, h1, h2, Q, h3, h4⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  refine Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion h2 (Set.mem_biUnion ⟨e, h1, rfl⟩ ⟨Q, h3.1, ?_⟩))
  funext v
  rcases v with t | t | t | t
  exacts [rfl, rfl, (h3.2 t).symm, (h4 t).symm]

def w941062 (π : w478944) (τ : v359570 (v973332 π)) : ℝ := ⨆ w : v673867 π.n₀ π.n₁,
  v887172 τ.v (Matrix.of fun i j => τ.φ (.inr (.inr (.inr (⟨w, i⟩, j)))))
    (wt τ.v (fun i => τ.φ (.inr (.inl i))) (fun j => τ.φ (.inr (.inr (.inl j)))) w)

theorem w541951 (w851052 : w013036) (mm : w450891) (w965897 : w256873) : v174850 v973332 w941062 := by
  refine (w851052.mon.many (w577522 w478944.n₀ w478944.n₁) fun P _ ρ h w => ?_).1
  obtain ⟨hg, -, h₀, h₁, -, hs, hM⟩ := w050328 h
  have hw := w873998 h₀ h₁ w
  exact (mm P (fun π => v973332 (ρ π)) (fun π => Fin (ρ π).M) (fun π => dim (ρ π).g (w π)) _ _
    (((w733139.const 2).mul hw).v121055.mul hg.v121055) (.fin hM) (fun P' _ υ _ j => w851052.alg.atom _) fun P' _ υ t j =>
      w965897 P' (fun π => v973332 (ρ (υ π))) _ _ (fun π => w (υ π)) (fun _ i => .inr (.inl i)) (fun _ i => .inr (.inr (.inl i)))
        j (hs.comp t) (hw.comp t)).2.1

theorem w305471 (w344057 : v425721.v602443) (w613781 : v819083) {K : Type} [Field K] [Algebra w687479 K] [w030724 w687479 K]
    {X : Frame w687479 K} {s L w M r : ℕ} {b : Fin s → w687479} {Q : Fin M → w877358 w687479 K} {f : Fin r → K} (hb : v782116 X b)
    (hw : 0 < w) (hL : w514595 X s w L) (hQ : Set.range Q = w623496 X b L) (hf : v359387 X w f) {v : AbsoluteValue w687479 ℝ}
    (w573381 : IsNonarchimedean v) (hu : v (L.factorial : w687479) = 1) {m : ℝ} (hm : 0 < m)
    (h : m * v887172 v (w479701 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ 1) : w623087 v X b w f (-Real.log m) := by
  refine ⟨hf.2, fun c => ?_⟩
  obtain ⟨p1, -, p2⟩ := w613781 w687479 K X s b hb L w M Q r f hw hL hQ (v359387.v509008 hf)
  have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) w j := by
    obtain ⟨c, h, h'⟩ := (p2 v).1 j
    exact h' ▸ v.pos h
  have le : v887172 v (w479701 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ Real.exp (-Real.log m) := by
    rwa [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
  obtain ⟨d1, d2⟩ := (w344057.w316019 w687479 (Fin M) _ v _ _ w573381 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    (((w344057.w581994 w687479 (Fin M) _ (w479701 Q f)).2 v _ fun j => (pos j).le).2.2.2.2 (p1 hf.1) pos) c
  rw [(p2 v).2 w573381 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end w079368

open w079368 in
theorem w457091 : w070198 := by
  intro ⟨k, _, w161593, hp, w344057, sp⟩ w851052 wl w344810 ⟨c, w525304, w379032⟩ en li mm w965897
  have re := w678756 k.w482450 w161593.w308158
  have w613781 := w596270 k.w482450 w161593.w762185 re (w135442 k.w482450 w161593 re)
    (w695315 k.w482450 w161593 w161593.w801561 (w045527 w161593.poly) re)
  have w425014 := w856862 sp (w575336 w344057.w581994 (w793744 k.w482450 w161593.w308158 re) (w714954 k.w482450 w161593 w161593.w801561 re))
    (w886986 sp)
  obtain ⟨-, w482155, -, -, -, w684822, -⟩ := w050328 (P := w478944) .id'
  obtain ⟨d, w456816⟩ := v879284 w851052 wl (V := v973332) w482155 (fun _ => .inl) (fun _ t => t) w855058 (w241640 w851052 wl) (w642992 w344810)
  obtain ⟨c₁, t₁, h₁⟩ := w851052.height w478944 v973332 _ _ _ (w258960 w482155) d w456816 (fun π => Fin π.s)
    (fun π τ i => τ.φ (.inr (.inl i))) ⟨.fin w684822, w851052.alg.atom _⟩
  obtain ⟨c₂, t₂, h₂⟩ := w851052.clear w478944 v973332 _ _ _ (w258960 w482155) d w456816 _ (w541951 w851052 mm w965897)
  obtain ⟨B, w144969, w734432, hB⟩ := (t₁.v508012.w896357 t₂.v146156).bound
  refine ⟨fun p => c p.2, fun p => B (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + c p.2 + c p.2 +
    c p.2 * c p.2 * (c p.2 + 1) * c p.2), by fun_prop, by fun_prop, fun g n n₀ n₁ hg h₀ h₁' =>
      ⟨_, _, rfl, rfl, Nat.cast_nonneg _, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  obtain ⟨X, s, b, e, hex, hf⟩ := w379032 K C.z C.G g n n₀ n₁ _ C.w284285 hK hg h₀ h₁' le_rfl
  simp only
  set N := c (n, n₀, n₁)
  obtain ⟨M, hM, Q, hQ⟩ := en w687479 K X s b hf.branch N
  obtain ⟨σ, C', j, X', w609610, hz, hx, hl, hσ, hm, he⟩ := li K C.z X C.w284285.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j X.x := .of_forall fun _ => hx
  let π : w478944 := ⟨g, n, n₀, n₁, N, s, M⟩
  let y : v973332 π → w687479 := Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
    fun t => (Q t.2).val (e t.1.1 t.1.2)))
  obtain ⟨_, e1, e2, w694113⟩ := ((w886986 sp _ _ _ _ _ _ _ _ hl X (fun _ => X') _ hX hσ g n₀ n₁ N N C.z s b e hf).and
    ((w436134 sp hl hσ (X := fun _ => X') hX hQ).and (w574793 hσ (X := fun _ => X') hX Q))).exists
  have hR : ∃ C₁ : w523303, C₁.w943908 (2 * n) ∧ v827334 (fun t => (σ ∘ y) (.inl t)) C₁.z ∧ w855058 π (σ ∘ y) C₁ :=
    ⟨C', (hm n _ (v452872 C.w284285)).2, (hm n _ (v452872 C.w284285)).1, X', fun w i => j (e w i), hz ▸ e1, he N s b hex,
      fun i => w609610 (Q i), ⟨e2, fun i => (congrFun w694113 i).symm⟩,
        fun t => (hσ.val (Q t.2) (e t.1.1 t.1.2)).exists.choose_spec.symm⟩
  obtain ⟨r1, r2⟩ := w425014 n F K C g n₀ n₁ N N X s b e hf fun i => (hex i).imp_left fun ⟨m, _, h⟩ => ⟨m, h⟩
  obtain ⟨u1, w780697⟩ := w480952 hp C (box (n := n))
  have hc := hf.card
  have hA : (c₁ π : ℝ) + |c₂ π| ≤ B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (w734432 ?_)))
    have : s * s * (N + 1) * v957260 X ≤ N * N * (N + 1) * N := by gcongr <;> omega
    show g + n + n₀ + n₁ + N + s + M ≤ _
    omega
  have le (A : ℝ) (hC : A ≤ c₁ π + |c₂ π|) : A * (ht (y ∘ .inl) + 1) ≤
      B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) * (C.H + 1) :=
    mul_le_mul (hC.trans hA) (add_le_add_left w780697 1) (add_nonneg u1 zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨m, m1, w066881, w894543⟩ := h₂ π σ y hR F fun t => C.rat _
  refine ⟨N, X, s, b, e, hf, hf.branch, hc, hf.ne, r1, r2,
    (h₁ π σ y .trivial hR).1.trans (le _ (le_add_of_nonneg_right (abs_nonneg _))), m, m1,
    w066881.trans (mul_le_mul_of_nonneg_left (le _ ((le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (Nat.cast_nonneg _)), fun v w573381 hu w hw => ?_⟩
  have hw' := w073174 h₀ h₁' hw
  refine w305471 w344057 w613781 hf.branch (by omega) (hf.w253013.1.mono hw'.2) hQ (hf.basis w hw).1 w573381 hu
    (v.pos (Nat.cast_ne_zero.2 m1)) (le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) (w894543 v w573381))
  exact le_ciSup (f := fun w : v673867 n₀ n₁ => v887172 v (w479701 Q (e w)) (wt v b (fun j => (Q j).val X.x) w))
    (Set.finite_range _).bddAbove ⟨w, hw⟩

end w439130.w618655
