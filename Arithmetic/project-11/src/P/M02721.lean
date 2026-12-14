import P.M66795

noncomputable section

namespace w403962.w300987
open w357961 w439130
open w357961.w560388 (w689164 w816080)
open scoped NNReal

variable {T : w439130.w673368} {s : w816080} {m : ℕ}

private theorem w004784 (h : w038599 T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.w049450.card.2.2.trans_le h.w470813)

private theorem w486243 (h : w038599 T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := w004784 h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem w133414 (h : w038599 T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (w004784 h)

private theorem w890214 (h : T.v855993) (l : T.ι) : ∃ β : G.w036615 T.dep, G.w036615.v153197 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem w927974 (h : T.v855993) (U : Finset T.ι) : G.o097893 T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.w036615 T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem w330125 (h : w038599 T s m) {a : w226221 T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (w117673 : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (w523915 : |a.β| ≤ 2 * (m : ℝ) ^ 3) : w226221.v732368 T m a :=
  ⟨hle, w117673, w523915, fun _ => hy ▸ h.w049450.zero⟩

private theorem w162761 (β β' : G.w036615 T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.w036615 T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | w713276 <;> simp [*]

private theorem w131883 (h : w038599 T s m) (β : G.w036615 T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    w226221.v732368 T m (G.w816080.w907786 T.dep β α) ∧ w226221.v414455 T (G.w816080.w907786 T.dep β α) :=
  ⟨w330125 h rfl (fun β' => ⟨w162761 β β', w162761 β β'⟩)
    ⟨β, .inl (by simp [G.w816080.w907786])⟩ hα, rfl, le_rfl⟩

private theorem w946163 (h : w038599 T s m) (β : G.w036615 T.dep) :
    w226221.v732368 T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      w226221.v414455 T (⟨0, 0, Pi.single β 1, 0⟩ : w226221 T) :=
  ⟨w330125 h rfl (fun β' => ⟨zero_le_one, w162761 β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem w870292 (h : w038599 T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (w117673 : ∃ l, 1 / 2 ≤ ω l) (w730233 : 0 ≤ γ) (hγ : γ ≤ m) :
    w226221.v732368 T m (G.w816080.v036057 T.dep s ω γ) ∧
      w226221.v414455 T (G.w816080.v036057 T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := w117673
  obtain ⟨β, rfl⟩ := w890214 h.w049450 l
  refine ⟨w330125 h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right w730233 h.w880545
  have := w133414 h
  exact w486243 h (x := γ * s.N) (by nlinarith [s.w161285]) (by linarith)

private theorem w595484 (h : w038599 T s m) {y : w127686 T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    w226221.v732368 T m (G.w816080.w305471 T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := w890214 h.w049450 l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.w816080.w305471]
    split_ifs <;> simp
  · simp [G.w816080.w305471, hl]
  have hnb : (G.o097893 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (w927974 h.w049450 U).trans (Nat.pow_le_pow_left h.w470813 2)
  have hA : (G.o097893 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.w349825 s.w722946.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.w880545
  have := mul_nonneg (Nat.cast_nonneg (G.o097893 T.dep U)) s.w722946.le
  have := mul_nonneg hθ₀ s.w161285.le
  exact w486243 h (by simp only [G.w816080.w305471]; linarith)
    (by simp only [G.w816080.w305471]; nlinarith)

private theorem w778623 (h : w038599 T s m) :
    (G.w816080.M T.dep s : w689164 (w226221 T)).v783589
      (fun a => w226221.v732368 T m a ∧ w226221.v414455 T a) := by
  have := w133414 h
  have hβ (β : G.w036615 T.dep) : (G.w816080.w142726 T.dep s β : w689164 (w226221 T)).v783589
      (fun a => w226221.v732368 T m a ∧ w226221.v414455 T a) :=
    ⟨w131883 h β (w486243 h (by linarith [s.w722946])
      (by linarith [h.w349825])), w946163 h β⟩
  obtain ⟨l⟩ := h.w049450.ne
  obtain ⟨β₀, -⟩ := w890214 h.w049450 l
  unfold G.w816080.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (w689164.w681540 ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem w875965 (h : w038599 T s m) :
    (G.w816080.v129527 T.dep s : w689164 (w226221 T)).v783589
      (fun a => w226221.v732368 T m a ∧ w226221.v414455 T a) := by
  have hm := w004784 h
  obtain ⟨l⟩ := h.w049450.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.w421817, h.w880545, s.ε_pos, s.w161285]
  have := w133414 h
  refine ⟨w778623 h, (w689164.w103885 ..).2 ⟨w870292 h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => w131883 h β ?_⟩⟩
  exact w486243 h (by nlinarith [s.w722946, s.ε_pos, s.w161285])
    (by linarith [h.w349825])

theorem w310499 (h : w038599 T s m) :
    (G.w816080.M T.dep s : w689164 (w226221 T)).v783589
        (fun a => w226221.v732368 T m a ∧ w226221.v414455 T a) ∧
      (G.w816080.v129527 T.dep s : w689164 (w226221 T)).v783589
        (fun a => w226221.v732368 T m a ∧ w226221.v414455 T a) :=
  ⟨w778623 h, w875965 h⟩

theorem w709725 : w164589 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.w470813
  have hfix (a : w226221 T) (ha : w226221.v732368 T m a ∧ w226221.v414455 T a) :
      w226221.v732368 T m a ∧ w226221.w229208 T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (w778623 h).mono hfix
  have hO := (w875965 h).mono hfix
  refine w689164.v783589.v011456 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, w595484 h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, w117673, w730233, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (w870292 h hω w117673 w730233 (hγ.trans hk))⟩, hO⟩

theorem w208978 : w495491 := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : w226221 T) (ha : w226221.v732368 T m a ∧ w226221.v414455 T a) :
      w226221.v732368 T m a ∧ w226221.w229208 T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(w778623 h).mono hfix, w595484 h hU hθ₀ (hθ.trans (by exact_mod_cast h.w470813))
    nofun, .inl rfl⟩, (w875965 h).mono hfix⟩

end w403962.w300987
