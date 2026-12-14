module

public import P.M14304

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w243668
open v746865
variable {A : v746865} {σ : w584766}

theorem w709891 (l l' : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ l.m J + l'.m J)
    (sq_nonneg ((l.m J : ℝ) - l'.m J))]
theorem w457994 (l l' : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.v543941] with J h h' pos
  rintro k (i | i) <;> [refine (h k i).trans ?_; refine (h' k i).trans ?_] <;>
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp) pos.le)
theorem w655877 (l l' : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l'.norm
  refine ⟨c, hc.mono fun J h => ?_⟩
  rintro k (i | i)
  · simpa using (Real.exp_pos _).le
  · exact h k i
def v678372 (l l' : w243668 A σ) : w243668 A σ :=
  v376620 (fun J => w550236 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => w999643 (l.word J) (l'.word J)) (w709891 l l') (w457994 l l')

def w609632 (l l' : w243668 A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  w550236 (l.S J) (l'.S J) ⊓ v747052.Sub.v663963 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem w263072 {l l' : w243668 A σ} {J : ℕ} {x} : x ∈ (w609632 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      w357961.v089970 A.M.W (l.t J) (x ∘ .inl) + w357961.v089970 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [w609632, v747052.Sub.v695908, v747052.Sub.v205885, v747052.Sub.v860310, w015096]
  exact Iff.rfl
theorem w110062 (l l' : w243668 A σ) (J : ℕ) : A.v968609 (w609632 l l' J) := by
  exact w067405 (w999643 (l.word J) (l'.word J)) (w258868 _ w870049)
def v551651 (l l' : w243668 A σ) : w243668 A σ :=
  v376620 (w609632 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (w110062 l l') (w709891 l l')
    (w655877 l l')

theorem w611988 (l l' : w243668 A σ) : l ≤ v678372 l l' := by
  refine w744365.2 ⟨fun _ => Matrix.fromRows (w996693 ℚ id) 0, (w315006 _).v325429 v281080,
    .of_forall fun J x hx => ?_⟩
  rw [w668979, w491894, w237600]
  exact ⟨v747052.Sub.w509559.2 ⟨hx, zero_mem _⟩, by simp [w015096]; exact map_zero _⟩
theorem w668548 (l l' : w243668 A σ) : l' ≤ v678372 l l' := by
  refine w744365.2 ⟨fun _ => Matrix.fromRows 0 (w996693 ℚ id), v281080.v325429 (w315006 _),
    .of_forall fun J x hx => ?_⟩
  rw [w668979, w491894, w237600]
  exact ⟨v747052.Sub.w509559.2 ⟨zero_mem _, hx⟩, by simp [w015096]; exact map_zero _⟩
theorem w585488 (l l' : w243668 A σ) : v551651 l l' ≤ l := by
  refine w397705.2 ⟨fun _ => -w996693 ℚ Sum.inl, (w315006 _).v480196, .of_forall fun J x hx => ?_⟩
  obtain ⟨⟨h₁, -⟩, h₃⟩ := w263072.1 hx
  rw [w680580, w491894, w015096, w237600, zero_add, map_neg]
  exact ⟨neg_mem h₁, eq_neg_of_add_eq_zero_right h₃⟩
theorem w667962 (l l' : w243668 A σ) : v551651 l l' ≤ l' := by
  refine w397705.2 ⟨fun _ => w996693 ℚ Sum.inr, w315006 _, .of_forall fun J x hx => ?_⟩
  rw [w491894, w015096, w237600, zero_add]
  exact ⟨(w263072.1 hx).1.2, rfl⟩

theorem w909248.mono {l l' : w243668 A σ} (h : l.w909248) (le : l ≤ l') : l'.w909248 := by
  exact h.imp fun _ hφ => hφ.trans le
theorem w685155 : (o : w243668 A σ).w909248 := by
  exact ⟨0, by simpa using w842307 o⟩
theorem w799463 (l : w243668 A σ) {ϑ w769879 : ℝ} (h : ϑ ≤ w769879) : v156606 ϑ l ≤ v156606 w769879 l := by
  simpa using (w836975 _ (sub_nonneg.2 h) _).trans (w806064 ϑ (w769879 - ϑ) l).1
theorem w909248.v551651 {l l' : w243668 A σ} (h : l.w909248) (h' : l'.w909248) : (v551651 l l').w909248 := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, ev⟩ := v940827.1 ((w799463 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', w521630⟩ :=
    v940827.1 ((w799463 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', w187835.2
    ⟨fun J => Matrix.fromRows (-g J) (g' J), hg.v480196.v325429 hg', ?_⟩⟩
  filter_upwards [ev, w521630] with J e e' x hx
  obtain ⟨m, v⟩ := e x hx
  obtain ⟨m', v'⟩ := e' x hx
  rw [w668979, w680580]
  refine ⟨w263072.2 ⟨⟨neg_mem m, m'⟩, ?_⟩, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_neg, ← v, ← v', neg_add_cancel]
  · rw [w015096, w237600, zero_add]
    exact v'

theorem w701943 (d : v622112 A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.w921249 S t + d.w921249 S' t' - d.w921249 (w550236 S S') (Matrix.fromCols t t') := by
  classical
  have p₁ := d.w367085 hS hS' t t' (ht ▸ le_top)
  set K := w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t t') ⊥
  have p₂ := d.w912273 (S := K) (w067405 (w999643 hS hS') (w258868 _ w870049)) t'
    (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1)
  have e₂ : (K.map (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1) : A.M.Sub ι') = S' := by
    refine v747052.Sub.w998530 fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
      rw [w015096, w237600, zero_add, v834731]
      exact hx
    · obtain ⟨z, hz, hz'⟩ := v747052.Sub.v501117.1 (ht ▸ v747052.Sub.v900321 (-w357961.v089970 A.M.W t' y))
      refine v747052.Sub.v501117.2
        ⟨Sum.elim z y, ⟨⟨hz, hy⟩, v747052.Sub.v205885.2 (v747052.Sub.v860310.2 ?_)⟩, by simp [w015096]⟩
      rw [w015096]
      simp [hz']
  have e₃ : K ⊓ v747052.Sub.v663963 (Matrix.fromCols 0 t') ⊥ =
      w550236 (S ⊓ v747052.Sub.v663963 t ⊥) (S' ⊓ v747052.Sub.v663963 t' ⊥) :=
    v747052.Sub.w998530 fun x => by
      simp only [K, v747052.Sub.v695908, v747052.Sub.w509559, v747052.Sub.v205885, v747052.Sub.v860310,
        w015096, w237600, zero_add]
      aesop
  have w692547 : ∀ {μ : Type} [Fintype μ] (X : A.M.Sub μ),
      (X.map (0 : Matrix Unit μ ℚ) : A.M.Sub Unit) ≤ ⊥ :=
    fun _ => v747052.Sub.v750146.2 (by rw [v747052.Sub.v306500]; exact le_top)
  have k₁ := w067405 hS (w258868 t w870049)
  have k₂ := w067405 hS' (w258868 t' w870049)
  have p₃ := d.w367085 k₁ k₂ (0 : Matrix Unit ι ℚ) 0 ((w692547 _).trans bot_le)
  rw [Matrix.fromCols_zero, d.w384732 (w999643 k₁ k₂) (le_bot_iff.1 (w692547 _)),
    d.w384732 k₁ (le_bot_iff.1 (w692547 _)), v747052.Sub.v306500, inf_top_eq] at p₃
  rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, e₂, e₃] at p₂
  linarith
private theorem w926569 {T : v556251} {S S' : T.Sub Unit} (hS : S ∈ T.L Unit) (hS' : S' ∈ T.L Unit)
    (le : S ≤ S') (e : T.tow738040.w907786 S = T.tow738040.w907786 S') : S = S' := by
  by_contra ne
  exact (T.tow738040.w391940 Unit (a := ⟨S, hS⟩) (b := ⟨S', hS'⟩)
    (lt_of_le_of_ne le fun h => ne (congrArg Subtype.val h))).ne e

variable {d : v622112 A} (R : (v956908 d σ).Real)

theorem w273717 (l l' : w243668 A σ) : R.U (v678372 l l') = R.U l ⊔ R.U l' := by
  have hX := (R.C.C Unit).sup_mem (R.mem l) (R.mem l')
  have le := sup_le (R.mono (w611988 l l')) (R.mono (w668548 l l'))
  refine le_antisymm (v556251.w733473 (R.mem _) hX fun φ => le_sup_left.trans
    (w926569 (R.C.w830435 φ _ hX) (R.C.w830435 φ _ (R.mem _)) (sup_le_sup_right le _)
      (tendsto_nhds_unique (w593141 R φ l l') (w442988 R φ))).ge) le
theorem w834383 {l l' : w243668 A σ} (h : l.w909248) (h' : l'.w909248) :
    R.U (v551651 l l') = R.U l ⊓ R.U l' := by
  obtain ⟨L₁, -, v₁⟩ := h.U R
  obtain ⟨L₂, -, v₂⟩ := h'.U R
  obtain ⟨L₃, -, v₃⟩ := (h.v551651 h').U R
  obtain ⟨-, -, w093647⟩ := (h.mono (w611988 l l')).U R
  rw [w273717 R] at w093647
  have w717726 := tendsto_nhds_unique (v₃.congr fun J => congrArg (· / σ.u J) (w232475 d J))
    (((v₁.add v₂).sub (w093647.congr fun J => congrArg (· / σ.u J) (w232475 d J))).congr' (by
      filter_upwards [h.w812854] with J w513829
      rw [w609632, w701943 d (l.word J) (l'.word J) (l'.t J) w513829]
      ring))
  have hI := (R.C.L Unit).inf_mem L₁ L₂
  have m := w738040.w384816 (N := R.C.tow738040) ⟨_, L₁⟩ ⟨_, L₂⟩
  rw [Sublattice.coe_sup, Sublattice.coe_inf] at m
  exact w926569 L₃ hI (le_inf (R.mono (w585488 l l')) (R.mono (w667962 l l')))
    (by linarith)

theorem w601800 (g : ℕ → w354531 v642603) {l l' : w243668 A σ} (h : l ≤ l') : v481252 g l ≤ v481252 g l' := by
  obtain ⟨G, hG, ev⟩ := h
  refine (⟨G, hG, ev.mono fun J w513829 => ⟨?_, ?_⟩⟩ : Le (v481252 g l) (v481252 g l'))
  · exact ((A.act.hom (g J)).w169061 _ _).symm.le.trans ((A.act.hom (g J)).mono w513829.1)
  · exact ((A.act.hom (g J)).mono w513829.2).trans_eq
      (((A.act.hom (g J)).w884161 _ _).trans (congrArg _ (A.act.hom (g J)).w696044))
theorem w161049 (g : ℕ → w354531 v642603) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) :
    (v481252 g (v121055 S h) : w243668 A σ) =
      v121055 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => w450670 _ (h J) := by
  simp only [v481252, v121055, v376620]
  congr
  exact funext fun J => (A.act.hom (g J)).w169061 _ _
theorem w408598 (g : ℕ → w354531 v642603) : (v481252 g o : w243668 A σ) = o := by
  exact (w161049 g _).trans (by simp only [v747052.Hom.w922136]; rfl)
end w243668
end w357961
