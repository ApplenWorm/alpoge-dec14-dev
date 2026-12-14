module
public import P.M43688
public import P.M43750
public import P.M19182
public import P.M00621

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : w566519} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem w382996 {w : w883580.Field.v690086.w178017 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).v463997 = 0) : (w381257 s u).v463997 = 0 := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).v463997 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).v463997 = 0
      rw [← w903466.v720974 (0 : w.W.M.F), w560912.w064075]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [w560912.w115079, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w166329 (w : w883580.Field.v690086.w178017 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.v462080]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem w121298 (w : w883580.Field.v690086.w178017 L) {sc : w816080} (G : w865716 (w.v072991 1) w.w809109)
    (C : v887503 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : v921748 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.w990750 k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, w131897 → w778835 w.D (G.w990750 k)) (w512847 : ∀ k < G.n, w369767 (Z k)) (V : Fin G.n → w131897 → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.w623945 1 (Z k)) :
    w.w937997 sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) => (C.S (G.n - i.1) i.2).w321324) V
      (w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 => (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y (Z w212697.1)) := by
  classical
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((w611616 (G.n - 0) 0 1).names (Z 0) (w512847 0 hnpos))
  have w579870 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have w621942 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).w321324
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun w212697 => (if h : w212697.1 < G.n then ⟨w212697.1, h⟩ else ⟨0, hnpos⟩, w212697.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.w223076 sc.ω (e i).2 (G.w990750 i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => w611616 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have w167635 : (w381257 s fun i => (J i).Y (Z i.1)) =
      w381257 s fun w212697 => (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y (Z w212697.1) := by
    refine w660159 fun i hi => ?_
    obtain ⟨k, τ'⟩ := i
    show (w611616 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, w849085 sc.n (a α) := fun α => C.w018420 _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, w166329 w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.v598649.ne')
  have hZ' : ∀ i ∈ s, w369767 (Z i.1) := fun i hi => w512847 i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.w623945 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have w130203 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.w880505]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [w130203, w621942, w579870]
  have h4 : 50 * w.w809109 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.w137594]
  have key := w.w789799 (sc := sc) (q := fun i => G.w990750 i.1) s hcard hN1 e hinj a ha0 ha J
    hF.w654594.2.2.1.2.1 hε₀ (fun i => Z i.1) hZ' V hV' hF.w694187 h1 h2 hF.w001496 hF.w198360 h3 h4
  rw [w167635] at key
  exact key

theorem w687698 (w : w883580.Field.v690086.w178017 L) {sc : w816080} (G : w865716 (w.v072991 1) w.w809109)
    (C : v887503 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : v921748 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.w990750 k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
    (γ γ₀ : w328301)
    (hγ : ∀ k < G.n, w205776 γ (G.X k) = w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 G.R o)
    (w730233 : ∀ k < G.n, v780494 (fun o => w.w623945 1 (w205776 γ₀ (w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 G.R o)) o ≠
      G.small (w.w623945 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 => (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y (w205776 γ₀ (w205776 γ (G.X w212697.1))))
      (w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 =>
        (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.w990750 w212697.1) (G.small (G.w603930 1) w212697.1 o)) ≤
      20 * sc.e := by
  classical
  have hω : w.w231743 sc.ω := hF.w654594.2.2.1.2.1
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.v304463
  have w916902 : (1 : ℝ) ≤ w.w809109 := w110546.trans w.w284840
  have hc : w.w809109 ≤ sc.T := by
    have w754179 : w.w809109 ^ 10 ≤ sc.T := hF.w654594.2.2.2
    have : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ w916902 (by norm_num)
    linarith
  have w341318 : G.w603930 1 = w.w623945 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have w932147 := w121298 w G C hF hnpos w611616 (fun k => w205776 γ₀ (w205776 γ (G.X k)))
    (fun k hk => ((G.w522353 hk).w205776 γ).w205776 γ₀) (fun α => w.w623945 1 (w205776 γ₀ (w205776 γ (G.X α)))) (fun α => rfl)
  have w707494 := w121298 w G C hF hnpos w611616 (fun k o => w909024 (w.v072991 1) (G.w990750 k) (G.small (G.w603930 1) k o))
    (fun k hk => G.w125368 (Or.inr rfl) hk) (fun α => G.small (G.w603930 1) α)
    (fun α => (G.w554645 (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have w078937 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.w432583
  have hτ1 : sc.τ ≤ 1 := by
    have hT : (0 : ℝ) < sc.T := by linarith [sc.w487912]
    have w251178 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT]
      have : sc.e ≤ 1 / sc.T := sc.w174030
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.w487912]
      linarith [sc.w487912]
    exact sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le hT.le) w251178)
  refine w883580.Field.v690086.w178017.w937997.v591684 w w932147 w707494 hω hc (fun α => ?_) (fun P hP => ?_)
  · have h := w730233 α α.2
    rw [← hγ α α.2, ← w341318] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have w572634 : P ∈ w.w467740 := hω hP
    have hQR : (0 : ℝ) < (G.w005243 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.w005243)
    have w481077 : (G.w005243 : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.w761746
      have h4 : (1 : ℝ) ≤ w.w809109 ^ 4 * G.w212115 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w916902) G.w992280
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.w005243 : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.w059889 P hP
    have w773064 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.w005243 : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.w005243 : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.w005243 : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.w005243 : ℝ) := by positivity
      have w143865 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have w982678 : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.w005243 : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 32 * G.w005243 := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans w481077
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.w990750 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have w404303 : w369767 fun o (α : Fin G.n) => G.X α o := by
      have h0 := G.w405995.comp (w904530 (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.w715382 w572634 sc.n (q := fun α : Fin G.n => G.w990750 α) G.B₀ w982678 hBN
      (fun α => w205776 γ₀ (w205776 γ (G.X α))) ((w404303.w205776 γ).w205776 γ₀)
    have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le w481077
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.w005243 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR w481077
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.w282656]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans w032394⟩

end w883580.Field.w865716
