import P.M46347
import P.M89388

noncomputable section

namespace w439130.w893729.v999155.w386538

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

open NumberField

structure v520023 (g n n₀ n₁ N L₁ J m s r n' : ℕ) (A₀ : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ) : Type 1 where
  (F K E : Type)
  [i₁ : Field F]
  [i₂ : Algebra F w687479]
  [i₃ : Field K]
  [i₄ : Algebra w687479 K]
  [i₅ : w030724 w687479 K]
  [i₆ : Field E]
  [i₇ : NumberField E]
  [w548869 : Algebra E w687479]
  C : w209440 F K n
  X : Frame w687479 K
  b : Fin s → w687479
  e : ∀ w, Fin (dim g w) → K
  u : Fin r → Fin s → w687479
  T : Ext E
  c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) w687479
  q : Fin g → w687479
  (h V y l : ℝ)
  fixed : v414455 g n₀ n₁ N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)
  w277042 : w673959 p b u
  hc : ∀ ν, q ν ≠ 0 ∧ ∀ w ∈ v673867 n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (c ν w i) ≤ h
  hq : ht q ≤ h
  hu : ∀ a, ht (u a) ≤ h
  upper : ∀ A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    ∀ D : w194980 w687479 K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.w619450 →
        D.v952775.v251885 (algebraMap E w687479).fieldRange ∧ (v869863 T (fun v => D.v952775.w768158 J v) →
          T.v333875 (fun v => D.v952775.w768158 J v) + l ≤ m * (m - 1) / 2 * y + finrank ℚ E * V)

attribute [instance] v520023.i₁ v520023.i₂ v520023.i₃ v520023.i₄ v520023.i₅ v520023.i₆ v520023.i₇ v520023.w548869

abbrev w851305 (g n n₀ n₁ s r : ℕ) : Type := (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) ⊕ Fin g ⊕
  (Σ x : Fin g × v673867 n₀ n₁, Fin (dim g x.2) × Fin (dim g x.2))

variable {g n n₀ n₁ N L₁ J m s r n' : ℕ} {A₀ : ℝ} {p : Fin n' → MvPolynomial (Fin s) ℤ}

def v520023.a (c : v520023 g n n₀ n₁ N L₁ J m s r n' A₀ p) : w851305 g n n₀ n₁ s r → w687479 :=
  Sum.elim (fun t => c.C.G.coeff (box t)) <| Sum.elim c.b <| Sum.elim (fun t => c.u t.1 t.2) <| Sum.elim c.q
    fun t => c.c t.1.1 t.1.2 t.2.1 t.2.2

theorem v520023.w842995 (hp : v010040.w110534) (hj : v850939) (hA : 0 ≤ A₀) (c : v520023 g n n₀ n₁ N L₁ J m s r n' A₀ p) :
    0 ≤ c.h ∧ 0 ≤ c.C.H ∧ ht c.a ≤ Fintype.card (w851305 g n n₀ n₁ s r) * ((A₀ + 1) * (c.C.H + 1 + c.h)) := by
  have h0 : 0 ≤ c.h := (w552000 hp _).trans c.hq
  have h1 : 0 ≤ c.C.H := w552000 hp _
  have h2 : 0 ≤ A₀ * (c.C.H + 1) := by positivity
  have h3 : 0 ≤ A₀ * c.h := by positivity
  refine ⟨h0, h1, hj _ _ _ ?_⟩
  rintro (t | t | t | t | t)
  · have := (w658758 hp (fun t => c.C.G.coeff (box t)) t).trans (w480952 hp c.C box).2
    exact this.trans (by nlinarith)
  · exact ((w658758 hp c.b t).trans c.hb).trans (by nlinarith)
  · exact ((w658758 hp (c.u t.1) t.2).trans (c.hu t.1)).trans (by nlinarith)
  · exact ((w658758 hp c.q t).trans c.hq).trans (by nlinarith)
  · exact ((w658758 hp (c.c t.1.1 t.1.2 t.2.1) t.2.2).trans (((c.hc t.1.1).2 _ t.1.2.2).2 _)).trans (by nlinarith)

theorem v006164 (sp : v234420.v602443) (ta : v732650) (w590779 : w515021) (w857745 : v061018) (w974735 : w938593) (bu : w806347) {A : ℕ}
    (hn : w670288 g n₀ n₁ A) (hm : 2 ≤ m) (hL : (N + 1) ^ 2 ≤ L₁) (U : Ultrafilter ℕ)
    (c : ℕ → v520023 g n n₀ n₁ N L₁ J m s r n' A₀ p) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ i in U,
      (c i).l ≤ m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * ((c i).V + (ε * ht (c i).a + C)) := by
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.w701285 ℕ U w687479 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (w851305 g n n₀ n₁ s r) (fun t i => (c i).a t) (fun i => (c i).C.w284285)
    fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := w664375 μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := w030724.w026728 F₀
  let b₀ : Fin s → k₀ := fun j => a₀ (.inr (.inl j))
  let u₀ : Fin r → Fin s → k₀ := fun a j => a₀ (.inr (.inr (.inl (a, j))))
  let q₀ : Fin g → k₀ := fun ν => a₀ (.inr (.inr (.inr (.inl ν))))
  let c₀ : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k₀ := fun ν w i j =>
    if h : w ∈ v673867 n₀ n₁ then a₀ (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (b₀ j)) = (c i).b ∧
      (fun a j => φ i (u₀ a j)) = (c i).u ∧ (fun ν => φ i (q₀ ν)) = (c i).q ∧ (fun t => φ i (a₀ t)) = (c i).a ∧
      ∀ ν, ∀ w ∈ v673867 n₀ n₁, (c₀ ν w).map (φ i) = (c i).c ν w := hz.mono fun i h =>
    ⟨funext h.1, funext fun j => h.2 _, funext fun a => funext fun j => h.2 _, funext fun ν => h.2 _, funext h.2,
      fun ν w hw => by ext x y; simp only [c₀, dif_pos hw]; exact h.2 _⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := w974735 ℕ U k₀ F₀ w687479 _ φ Φ hl g n₀ n₁ N N z₀ s b₀ (fun i => (c i).X) (fun i => (c i).e)
    (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨w764768, hσ⟩ := sp.w683356 ℕ U k₀ F₀ w687479 _ φ Φ hl
  obtain ⟨M, M', M₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := bu k₀ F₀ g n₀ n₁ m s r N N _ L₁ z₀ X₀ b₀ e₀ u₀ hf hm
    (w576804 hf.card m).1 ((w576804 hf.card m).2 _ hL) A q₀ c₀ fun ν => by
      refine ⟨fun h0 => ?_, fun w hw h0 => ?_⟩
      · obtain ⟨i, h1, h2⟩ := (he.and hl.const.v665726).exists
        exact ((c i).hc ν).1 (by rw [← congrFun h1.2.2.2.1 ν, h0, h2])
      · obtain ⟨i, h1, h2, h3⟩ := (he.and (hl.const.v665726.and (hl.const.det (c₀ ν w)))).exists
        exact (((c i).hc ν).2 w hw).1 (by rw [← h1.2.2.2.2.2 ν w hw, ← h3, h0, h2])
  set D₀ : w194980 k₀ F₀ ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ :=
    ⟨X₀, b₀, u₀, q₀, fun ν w i => ∑ j, c₀ ν w i j • e₀ w j, f, f₁, Q, Q', Q₁⟩ with w341762
  have hG : ∀ᶠ i in U, ∀ ν, ∀ w ∈ v673867 n₀ n₁, ∀ x,
      Φ i (∑ j, c₀ ν w x j • e₀ w j) = ∑ j, φ i (c₀ ν w x j) • Φ i (e₀ w j) :=
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w _ => eventually_all.mpr fun x => w977758.v248192 hl _ _
  have key : ∀ᶠ i in U, (D₀.v952775.map (φ i)).v251885 (algebraMap (c i).E w687479).fieldRange ∧
      (v869863 (c i).T (fun v => (D₀.v952775.map (φ i)).w768158 J v) → (c i).T.v333875 (fun v => (D₀.v952775.map (φ i)).w768158 J v) + (c i).l ≤
        m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * (c i).V) := by
    filter_upwards [w590779 ℕ U k₀ F₀ w687479 _ φ Φ hl X₀ (fun i => (c i).X) w764768 (hx.mono fun _ h => h.1) hσ _ D₀ rfl hD, he, hx,
      hG] with i h1 h2 h3 h4
    obtain ⟨h5, w911673⟩ := (D₀.push (c i).X (φ i) (Φ i) (w764768 i)).swap (fun ν w x => ∑ j, (c i).c ν w x j • (c i).e w j)
      (fun ν w hw => funext fun x => by
        refine Eq.trans ?_ (h4 ν w hw x).symm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h2.2.2.2.2.2 ν w hw, h3.2 w hw j]
        rfl) h1.1
    rw [← h1.2, ← w911673]
    refine (c i).upper A M M' M₁ σ σ' σ₁ (fun j => Φ i (f j)) (fun j => Φ i (f₁ j)) (fun j => w764768 i (Q j))
      (fun j => w764768 i (Q' j)) (fun j => w764768 i (Q₁ j)) _ ?_ h5
    rw [← h2.2.1, ← h2.2.2.1, ← h2.2.2.2.1]
    rfl
  have htan : w673959 p b₀ u₀ := by
    obtain ⟨i, h1, h2⟩ := (he.and ((ta k₀ s r n' p b₀ u₀).2 ℕ w687479 U φ hl.const)).exists
    exact h2.mp (by rw [h1.2.1, h1.2.2.1]; exact (c i).w277042)
  obtain ⟨C, Z, w512847, hC⟩ := w857745 ℕ U k₀ φ _ a₀ hl.const halg _ F₀ D₀ J n' p _ hD hn htan
    (v037641.w696245 hl.const (fun i => (algebraMap (c i).E w687479).fieldRange) _ (key.mono fun _ h => h.1)) ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, key, he, (eventually_all_finset Z).mpr fun x hx => (hl.const.w034967 _ x).mp (w512847 hx)]
    with i h1 h2 h3 h4
  obtain ⟨h5, w911673⟩ := h1 (c i).E (c i).T h4
  have h7 := h2.2 h5
  rw [h3.2.2.2.2.1] at w911673
  linarith

theorem finish (hp : v010040.w110534) (sp : v234420.v602443) (ta : v732650) (w590779 : w515021) (w857745 : v061018) (w484751 : v850939)
    (w886839 : w399436) (w974735 : w938593) (bu : w806347) (w032096 : v743419) : v419745 := by
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε
  by_cases hL : (N + 1) ^ 2 ≤ L₁
  swap
  · exact ⟨0, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V _ h => absurd h hL⟩
  have main : ∃ A₂ : ℝ, ∀ c : v520023 g n n₀ n₁ N L₁ J m s (s - n') n' A₀ p,
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) + A₂ + ε * c.h) := by
    by_contra hc
    push Not at hc
    choose c hc using fun i : ℕ => hc i
    set κ : ℝ := Fintype.card (w851305 g n n₀ n₁ s (s - n')) * (A₀ + 1) with hκ
    have w336326 : 0 ≤ κ := by positivity
    obtain ⟨C, hC⟩ := v006164 sp ta w590779 w857745 w974735 bu hn hm hL (hyperfilter ℕ) c (ε / (κ + 1)) (by positivity)
    obtain ⟨i, h1, h2⟩ := (hC.and (w399698 C)).exists
    obtain ⟨h3, h4, h5⟩ := (c i).w842995 hp w484751 hA
    rw [← mul_assoc, ← hκ] at h5
    have w911673 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1 + (c i).h) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h5.trans (by nlinarith)) hε.le
    have h7 : (finrank ℚ (c i).E : ℝ) * ((c i).V + (ε / (κ + 1) * ht (c i).a + C)) ≤
        finrank ℚ (c i).E * ((c i).V + ε * ((c i).C.H + 1) + i + ε * (c i).h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hc i]
  obtain ⟨A₂, h⟩ := main
  refine ⟨A₂, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf _ hV hb hs f w477261 => ?_⟩
  obtain rfl : r = s - n' := by have := hs.1; omega
  have w156263 : v359387 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim w687479 K X m (hf.w236986 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, w477261⟩
    rw [Set.finrank, w477261, h3 hm, hf.w236986, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := w032096 w687479 K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (w576804 hf.card m).1
    ((w576804 hf.card m).2 _ hL) f f₁ w156263 hV.1
  refine ⟨Z' ∪ Z, fun E _ _ _ T c q h' y l w512847 hc hq hu hy hl hvol hinf hfin => ?_⟩
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.v333875 y, T.v333875 l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩
  · have := (algebraMap E w687479).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD w398159
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E w687479).fieldRange (fun a ha => w512847 a (Finset.mem_union_left _ ha)) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD w398159
    subst hD
    have h4 := w886839 E T ⟨g, n₀, n₁, A, m, s, s - n', M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l w398159
      le_rfl w156263 hV (fun a ha => w512847 a (Finset.mem_union_right _ ha)) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩

end w439130.w893729.v999155.w386538
