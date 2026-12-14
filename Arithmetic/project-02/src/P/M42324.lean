import P.M82190
import P.M22239

noncomputable section

namespace w439130.w893729.w135607.v193216

open Module w902588 v425721 v234420 v999155 w848704 Filter IntermediateField NumberField
open scoped Classical

variable {g s M N : ℕ}

theorem w885523.w016616 (sp : v234420.v602443) {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [w030724 k₀ F₀]
    [∀ i, w030724 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hl : w977758 U φ Φ) {σ : ∀ i, w877358 k₀ F₀ → w877358 k (F i)}
    (hσ : w238469 U φ Φ σ) {X : ∀ i, Frame k (F i)} {D : w885523 k₀ F₀ g s M} (hX : ∀ᶠ i in U, (X i).x = Φ i D.X.x)
    (h : D.w619450 N) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).w619450 N ∧
      (D.push (X i) (φ i) (Φ i) (σ i)).w939384 = D.w939384.map (φ i) := by
  have w590779 (w) := (sp.w382262 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ w).2 (h.w236986 ▸ h.two)
  filter_upwards [w019365 hσ D.Q D.f₁, w019365 hσ D.Q D.f₂, w019365 hσ D.Q D.p, w019365 hσ D.Q fun j => D.X.D (D.p j),
    w019365 hσ D.Q D.q, w574793 hσ hX D.Q, hX,
    eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.p j),
    (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2, (sp.w064923 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ s D.b).1,
    w436134 sp hl hσ hX h.w623496, w083750 sp hl hX, w590779 1 (by omega) _ _ h.one, w590779 2 (by omega) _ _ h.w098123,
    w590779 7 (by omega) _ _ h.p, w590779 17 (by omega) _ _ h.q] with i h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580 w306891
  simp only [← h7, (X i).hD, mul_one] at w376869
  refine ⟨⟨h.two, w004267.trans h.w236986, w754179.mpr h.branch, w206190, ?_, h13, w428469, w147580, w306891⟩, ?_⟩
  · have := h.w253013
    simp only [w514595, ← h12] at this
    exact this
  · simp only [w885523.w939384, w885523.push, w189047.map, h1, h2, h3, h5, w911673, w376869, h4]

def w614323 (Z : Finset w687479) (y : AbsoluteValue w687479 ℝ → ℝ) (V : ℝ) : Prop := v010040.w066914 fun E _ _ _ =>
  ∀ T : Ext E, (∀ a ∈ Z, w231743 E a) → v869863 T y ∧ T.v333875 y = finrank ℚ E * V

section w911996

variable (w654577 : v425721.v602443) {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {φ : I → K → w687479} {κ : Type} [Finite κ] {a : κ → K} (hφ : w722995 U (B := fun _ => w687479) φ)
  (ha : Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K)
include w654577 hφ ha

theorem w630316 {f : v359570 K → ℝ} (hf : w540363 ⊤ f) : ∀ᶠ i in U, ∃ Z V, w614323 Z (fun v => f ⟨w687479, φ i, v⟩) V := by
  obtain ⟨S, T, -, -, hS, hT, h⟩ := hf
  filter_upwards [w654577.totals I U K φ κ a hφ ha S T hS hT _ h] with i hi
  exact ⟨(S ∪ T).image (φ i), _, fun E _ _ _ T' w512847 => hi E T' fun c hc => w512847 _ (Finset.mem_image_of_mem _ hc)⟩

theorem w783725 (ad : w900823) (hp : v010040.w110534) (w592866 : v866444) {f₁ f₂ f₃ : v359570 K → ℝ} (h₁ : w540363 ⊤ f₁)
    (h₂ : w540363 ⊤ f₂) (h₃ : w540363 ⊤ f₃) (n₁ n₂ n₃ : ℤ)
    (h : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ i : K →+* Ω,
      0 ≤ n₁ * v463997 (fun b : w267866 L t => f₁ ⟨Ω, i, w691979 b.1⟩) + n₂ * v463997 (fun b : w267866 L t => f₂ ⟨Ω, i, w691979 b.1⟩) +
        n₃ * v463997 fun b : w267866 L t => f₃ ⟨Ω, i, w691979 b.1⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, w614323 Z₁ (fun v => f₁ ⟨w687479, φ i, v⟩) V₁ →
      w614323 Z₂ (fun v => f₂ ⟨w687479, φ i, v⟩) V₂ → w614323 Z₃ (fun v => f₃ ⟨w687479, φ i, v⟩) V₃ →
        -(ε * ht (fun t => φ i (a t)) + C) ≤ n₁ * V₁ + n₂ * V₂ + n₃ * V₃ := by
  have tr := w654577.trop K ⊤
  obtain ⟨C, Z, -, hC⟩ := w654577.transfer I U K φ κ a hφ ha ⊤ _
    (tr.add _ _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂)) (tr.int _ n₃ h₃)) (fun L Ω _ _ _ t hB i => by
      have m := (ad.mean L Ω t hB).w327158
      have w233073 := (w654577.w453110 K L Ω t hB i).1 ⊤
      have e1 := m.add _ _ (w233073 _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂))) (w233073 _ (tr.int _ n₃ h₃))
      have e2 := m.add _ _ (w233073 _ (tr.int _ n₁ h₁)) (w233073 _ (tr.int _ n₂ h₂))
      exact (h L Ω t hB i).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _ (m.smul n₁ _ (w233073 _ h₁))
        (m.smul n₂ _ (w233073 _ h₂)))) (m.smul n₃ _ (w233073 _ h₃)))).symm) ε hε
  refine ⟨C, hC.mono fun i hi Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, w512847⟩ := w693740 hp (Z.image (φ i) ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := w592866 E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => w512847 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => w512847 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => w512847 x (by simp [hx])
  have h1 := (hi E T fun c hc => w512847 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ n₁ b₁).1 (s2 _ n₂ b₂).1
  rw [(s1 _ _ d1 (s2 _ n₃ b₃).1).2.1, d2, (s2 _ n₁ b₁).2, (s2 _ n₂ b₂).2, (s2 _ n₃ b₃).2, c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

end w911996

theorem w044013 {E : Type} [Field E] [NumberField E] [Algebra E w687479] (T : Ext E)
    {y : AbsoluteValue w687479 ℝ → ℝ} (h : v869863 T y) (h0 : ∀ v, 0 ≤ y v) (S : Finset (FinitePlace E)) :
    ∑ v ∈ S, y (T.fin v) ≤ T.v333875 y := by
  rw [Ext.v333875, finsum_eq_sum_of_support_subset (s := S ∪ h.toFinset) _ fun v w573381 =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset h).mpr w573381))]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => h0 _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)))

def v426013 (g N : ℕ) {K : Type} [Field K] [Algebra w687479 K] (X : Frame w687479 K) (b : Fin s → w687479) (A : ℝ) : Prop :=
  ∃ (V₁ V₂ V₃ : ℝ) (Z : Finset w687479), w566519 X b N 1 V₁ ∧ w566519 X b N 2 V₂ ∧ 4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + A ∧
    (g - 1) * V₃ ≤ (2 * g + 1) * (V₂ - V₁) + A ∧ v010040.w066914 fun E _ _ _ => ∀ (T : Ext E)
      (S : Finset (FinitePlace E)) (y : FinitePlace E → ℝ), (∀ a ∈ Z, w231743 E a) →
        (∀ v ∈ S, v820467 g (T.fin v) X b N (y v)) → ∑ v ∈ S, y v ≤ finrank ℚ E * V₃

theorem v426013.mono {K : Type} [Field K] [Algebra w687479 K] {X : Frame w687479 K} {b : Fin s → w687479} {A A' : ℝ}
    (h : v426013 g N X b A) (hA : A ≤ A') : v426013 g N X b A' := by
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V₁, V₂, V₃, Z, h1, h2, by linarith, by linarith, h5⟩

structure v520023 (g n N s : ℕ) (A₀ : ℝ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : Algebra F w687479]
  [i₃ : Field K]
  [i₄ : Algebra w687479 K]
  [i₅ : w030724 w687479 K]
  C : w209440 F K n
  X : Frame w687479 K
  b : Fin s → w687479
  e : ∀ w, Fin (dim g w) → K
  fixed : v414455 g 2 2 N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)

attribute [instance] v520023.i₁ v520023.i₂ v520023.i₃ v520023.i₄ v520023.i₅

variable {n : ℕ} {A₀ : ℝ}

def v520023.a (c : v520023 g n N s A₀) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s → w687479 :=
  Sum.elim (fun t => c.C.G.coeff (box t)) c.b

variable (k : w032377) (no : w845019) (w161593 : Val.v602443) (hp : v010040.w110534) (w654577 : v425721.v602443) (sp : v234420.v602443)
  (w944720 : w671344) (w596062 : w791292) (w788783 : w208598) (w899098 : v185394)
include k no w161593 hp w654577 sp w944720 w596062 w788783 w899098

theorem v006164 (U : Ultrafilter ℕ) (c : ℕ → v520023 g n N s A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, v426013 g (33 * N ^ 2) (c i).X (c i).b (ε * ht (c i).a + C) := by
  have re := w678756 k.w482450 w161593.w308158
  have w613781 := w596270 k.w482450 w161593.w762185 re (w135442 k.w482450 w161593 re)
    (w695315 k.w482450 w161593 w161593.w801561 (w045527 w161593.poly) re)
  have w592866 := w862626 w161593.w762185 hp
  have w991681 := w346445 k.w482450 w161593.w308158 w654577.w581994
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.w701285 ℕ U w687479 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n _ (fun t i => (c i).a t) (fun i => (c i).C.w284285) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := w664375 μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := w030724.w026728 F₀
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (a₀ (.inr j))) = (c i).b ∧
      (fun t => φ i (a₀ t)) = (c i).a := hz.mono fun i h => ⟨funext h.1, funext fun j => h.2 _, funext h.2⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := w994697 k.w482450 sp (w575336 w654577.w581994 (w793744 k.w482450 w161593.w308158 re)
    (w714954 k.w482450 w161593 w161593.w801561 re)) ℕ U k₀ F₀ w687479 _ φ Φ hl g 2 2 N N z₀ s (fun j => a₀ (.inr j))
    (fun i => (c i).X) (fun i => (c i).e) (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨σ, hσ⟩ := sp.w683356 ℕ U k₀ F₀ w687479 _ φ Φ hl
  obtain ⟨M, Q, hQ⟩ := w331569 k.w482450 w161593.w308158 k₀ F₀ X₀ s _ hf.branch (33 * N ^ 2)
  obtain ⟨⟨f₁, h₁⟩, hw⟩ := v059528 sp X₀ hf.w236986 hf.low.1
  obtain ⟨f₂, h₂⟩ := hw 2 le_rfl
  obtain ⟨p, h₇⟩ := hw 7 (by omega)
  obtain ⟨q, w179569⟩ := hw 17 (by omega)
  let D : w885523 k₀ F₀ g s M := ⟨X₀, fun j => a₀ (.inr j), Q, f₁, f₂, p, q⟩
  have hD : D.w619450 (33 * N ^ 2) := ⟨hf.low.1, hf.w236986, hf.branch, hQ,
    le_trans (w576804 hf.card 32).1 (by nlinarith [Nat.le_mul_self N]), h₁, h₂, h₇, w179569⟩
  obtain ⟨t₁, t₂, t₃⟩ := D.w939384.v288891 w654577 (w008882 w654577 (w287711 w654577))
  have base (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (hB : v696127 L t) (i : k₀ →+* Ω) :
      ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : w030724 Ω F) (D' : w885523 Ω F g s M), D'.w619450 (33 * N ^ 2) ∧
        D'.w939384 = D.w939384.map i := by
    have := hB.closed
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend k₀ F₀).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ k₀ F₀ Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.w683356 _ _ k₀ F₀ Ω _ _ _ hl
    obtain ⟨x, h⟩ := (w885523.w016616 sp hl hσ hX hD).exists
    exact ⟨F', _, _, inferInstance, _, h⟩
  obtain ⟨C₁, hC₁⟩ := w783725 w654577 hl.const halg k.w246212 hp w592866 t₁ t₂ t₃ (4 - 5 * g) g 0 (fun L Ω _ _ _ t hB i => by
    obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
    have := w281695 k w944720 w654577 sp re w613781 w899098 hB h1 no (w501935 k.w246212 w944720 w654577 w613781) w596062
    rw [h2] at this
    exact (this ((w654577.w453110 k₀ L Ω t hB i).1 ⊤ _ t₃)).1) hε
  obtain ⟨C₂, hC₂⟩ := w783725 w654577 hl.const halg k.w246212 hp w592866 t₁ t₂ t₃ (-(2 * g + 1)) (2 * g + 1) (1 - g)
    (fun L Ω _ _ _ t hB i => by
      obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
      have := w281695 k w944720 w654577 sp re w613781 w899098 hB h1 no (w501935 k.w246212 w944720 w654577 w613781) w596062
      rw [h2] at this
      exact (this ((w654577.w453110 k₀ L Ω t hB i).1 ⊤ _ t₃)).2) hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, he, w630316 w654577 hl.const halg t₁, w630316 w654577 hl.const halg t₂, w630316 w654577 hl.const halg t₃,
    w885523.w016616 sp hl hσ (D := D) (hx.mono fun _ h => h.1) hD]
    with i c1 c2 h ⟨Z₁, V₁, a₁⟩ ⟨Z₂, V₂, a₂⟩ ⟨Z₃, V₃, a₃⟩ ⟨ok, e⟩
  replace c1 := c1 _ _ _ _ _ _ a₁ a₂ a₃
  replace c2 := c2 _ _ _ _ _ _ a₁ a₂ a₃
  rw [h.2.2] at c1 c2
  push_cast at c1 c2
  simp only [← e] at a₁ a₂ a₃
  rw [← h.2.1]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T w512847 => ?_⟩,
    ⟨_, _, Z₂, ok.w098123.1, ok.w098123.2, fun E _ _ _ T w512847 => ?_⟩, by linarith [le_max_left C₁ C₂],
    by linarith [le_max_right C₁ C₂], fun E _ _ _ T S y w512847 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (w991681 w687479 _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.w253013.mono (by omega)) ok.w623496 (v359387.v509008 ok.one) v))) (a₁ E T w512847).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (w991681 w687479 _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.w253013.mono (by omega)) ok.w623496 (v359387.v509008 ok.w098123) v))) (a₂ E T w512847).2
  · exact (Finset.sum_le_sum fun v w573381 => w712182 k.w482450 re w613781 w654577.w581994 w991681 sp w788783 ok _ ((w592866 E T).1 v) (hy v w573381)).trans
      ((w044013 T (a₃ E T w512847).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T w512847).2)

theorem v656763 (hA : 0 ≤ A₀) {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    ∃ A : ℝ, ∀ c : v520023 g n N s A₀, v426013 g (33 * N ^ 2) c.X c.b (ε * c.C.H + A) := by
  by_contra hc
  push Not at hc
  choose c hc using fun i : ℕ => hc (ε + i)
  set κ : ℝ := Fintype.card ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin s) * (A₀ + 1) with hκ
  have w336326 : 0 ≤ κ := by positivity
  obtain ⟨C, hC⟩ := v006164 k no w161593 hp w654577 sp w944720 w596062 w788783 w899098 (hyperfilter ℕ) c (ε := ε / (κ + 1)) (by positivity)
  obtain ⟨i, h1, h2⟩ := (hC.and (w399698 C)).exists
  have h3 : 0 ≤ (c i).C.H := w552000 hp _
  have h4 := w289224 hp (w862626 w161593.w762185 hp) _ (c i).a ((A₀ + 1) * ((c i).C.H + 1)) (by
    rintro (t | t)
    · exact ((w658758 hp (fun t => (c i).C.G.coeff (box t)) t).trans (w480952 hp (c i).C box).2).trans (by nlinarith)
    · exact ((w658758 hp (c i).b t).trans (c i).hb).trans (by nlinarith))
  rw [← mul_assoc, ← hκ] at h4
  have h5 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  exact hc i (h1.mono (by linarith))

theorem _root_.w439130.w893729.w135607.w043798 : w076759 := by
  intro g n hg
  have re := w678756 k.w482450 w161593.w308158
  have w097175 := w575336 w654577.w581994 (w793744 k.w482450 w161593.w308158 re) (w714954 k.w482450 w161593 w161593.w801561 re)
  obtain ⟨N, A₀, hA, hS⟩ := w629875 hp w654577 sp (w623008 sp (w846045 k.w482450 k.w702554) w097175) (w886986 sp)
    (w856862 sp w097175 (w886986 sp)) (w423025 w654577 sp (w596270 k.w482450 w161593.w762185 re (w135442 k.w482450 w161593 re)
      (w695315 k.w482450 w161593 w161593.w801561 (w045527 w161593.poly) re)) (w331569 k.w482450 w161593.w308158)
      (w008882 w654577 (w287711 w654577)) (w886986 sp)) g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, fun ε hε => ?_⟩
  choose A h using v656763 (g := g) (n := n) (N := N) k no w161593 hp w654577 sp w944720 w596062 w788783 w899098 hA hε
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image A).bddAbove
  refine ⟨B, fun F K _ _ _ _ _ _ C hK => ?_⟩
  obtain ⟨L, X, s, b, e, hf, w942729⟩ := hS F K C hK
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := (h s ⟨F, K, C, X, b, e, hf.top, w942729.height⟩).mono
    (add_le_add_right (hB ⟨s, le_of_add_le_right w942729.card, rfl⟩) _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨w942729.branch, ⟨w942729.branch.inj, w942729.ne, w942729.w050415⟩, w942729.rat.1, w942729.card⟩, w942729.height, h1, h2,
    by simpa [add_assoc] using h3, fun E _ _ _ T S y w512847 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y w512847 hy) (by linarith)).trans ?_
  rw [mul_left_comm, add_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

end w439130.w893729.w135607.v193216
