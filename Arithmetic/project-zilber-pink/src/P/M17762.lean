module
public import P.M97227
public import P.M93504
public import P.M37892
public import P.M25350
public import P.M61309
public import P.M33164
public import P.M04793
public import P.M68071
public import P.M88747
public import P.M74183
public import P.M70893
public import P.M17602

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w173261

theorem w061660 (g : w566519) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.w616240 (g.w771401 i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.w158275 i →
      ∀ i', (g.w158275 i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.w706957 hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold w566519.w771401
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold w566519.w771401
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem w121644 {D ν κ : Type} [Fintype D] [DecidableEq D] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {X : ∀ γ, w131897 → w778835 D (w340002 γ)} (hX : w369767 fun o γ => X γ o)
    {pos : κ → ν} (hinj : Function.Injective pos) : w369767 fun o α => X (pos α) o := by
  classical
  let f : (∀ γ, w778835 D (w340002 γ)) →+ (∀ α, w778835 D (w340002 (pos α))) :=
    { toFun := fun x α => x (pos α), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if h : ∃ α, pos α = γ then cast (congrArg (fun γ => w778835 D (w340002 γ)) h.choose_spec)
      (y h.choose) else 0, ?_⟩
    funext α
    have h : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show (if h : ∃ α', pos α' = pos α then cast (congrArg (fun γ => w778835 D (w340002 γ)) h.choose_spec)
      (y h.choose) else 0) = y α
    rw [dif_pos h]
    have key : ∀ (α' : κ) (e : pos α' = pos α), cast (congrArg (fun γ => w778835 D (w340002 γ)) e) (y α') = y α := by
      intro α' e
      obtain rfl := hinj e
      rfl
    exact key _ h.choose_spec
  exact w369767.comp hX (w904530 f hsurj)

end w173261

open w173261 in
theorem w092136 (hH : w416668 L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
      (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w896872 K w340002 a Λ X pos ω W →
    ∀ (k : w328301) (w554734 w628812 : w036615), (∀ γ, w205776 k (X γ) = w367733 w X pos W γ) → (∀ α, w205776 k (W α) = W α) →
      w554734.Is (fun o α => X (pos α) o) → w628812.Is (fun o α => W α o) → w628812.w490609 (fun o γ => X γ o) →
      w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
    ∀ (hpos : K.U.w668408 fun α => w340002 (pos α)) (u : (w.A.res p.1.P).M.F),
      (u = 0 ∨ u = w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) hpos fun α => X (pos α))) →
      w560912.w746031 (w628812.top (w.A.res p.1.P)) (w628812.v480196 (w.A.res p.1.P)) u ∧ w530770 u (w628812.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ w628812.top (w.A.res p.1.P))) (u ⊞₂ w628812.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        w560912.w746031 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) u ∧ (∀ C, w747547 w p W C → 0 ≤ w530770 u C) ∧
        w225675 u ≤ w465045 ^ 3 := by
  obtain ⟨c₀, hc₀⟩ := w882517 hH
  refine ⟨c₀, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG k w554734 w628812 w012985 w074345 hBX w739831 w040574 w346359
    hpos u hu
  have w879478 := K.w509209
  rcases hu with rfl | rfl
  · have hT : k • w628812.top (w.A.res p.1.P) = w628812.top (w.A.res p.1.P) := by
      rw [w036615.Is.top w739831, w700113 k w739831.v807956]
      congr 1
      funext o α
      exact congrFun (w074345 α) o
    refine ⟨(w560912.w880964.w584887 (w130377 _ w628812) 0).2 (by simp), by simp, ?_,
      (w560912.w880964.w584887 (w130377 _ w554734) 0).2 (by simp), fun C _ => by simp, ?_⟩
    · rw [w305512, hT, dist_self]
      exact mul_nonneg (by norm_num) sc.w126749.le
    · rw [w986523]
      positivity
  · have w437185 : w369767 fun o α => X (pos α) o := w121644 hG.w297900 hG.inj
    have w442698 : ∀ α, w369767 (X (pos α)) := fun α => (w834876.1 w437185).1 α
    obtain ⟨Λ₁, w335891, -⟩ := K.good κ (fun α => w340002 (pos α)) id Function.injective_id hpos
    have e₁ : Λ₁.v749107 (fun α => X (pos α)) = K.U.w978769 (fun α => w340002 (pos α)) hpos (fun α => X (pos α)) :=
      w335891 _ w437185
    have hP2 : 2 ≤ w147085 p := (p.1.P).2.two_le
    have hd : (Fintype.card w.D : ℝ) ≤ w465045 := by
      have h2 : (2 : ℝ) ≤ w147085 p := by exact_mod_cast hP2
      have hlt : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
      calc (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := hlt.le
        _ ≤ (w147085 p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
        _ ≤ w465045 := K.w534064
    have w998640 : ∀ α, w225675 (Λ₁.part α (X (pos α))) ≤ w465045 ^ 2 := by
      intro α
      have hs := Λ₁.w803044 α (X (pos α)) (w442698 α)
      have hn := K.w679840
      have hx := w603083 (Λ₁.part α (X (pos α)))
      have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have w223204 : (Fintype.card w.D : ℝ) ^ 2 ≤ w465045 ^ 2 := pow_le_pow_left₀ w579870 hd 2
      have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * w465045 ^ 2 * w465045 := by
        have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2)
        calc 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y
            = 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) := by ring
          _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * w465045 := hm
          _ ≤ 2 * w465045 ^ 2 * w465045 := by nlinarith
      have h4 : w225675 (Λ₁.part α (X (pos α))) ^ 2 ≤ (w465045 ^ 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h4
    have w254702 : w225675 (K.U.w978769 (fun α => w340002 (pos α)) hpos (fun α => X (pos α))) ≤ w465045 ^ 3 := by
      rw [← e₁]
      calc w225675 (Λ₁.v749107 (fun α => X (pos α))) ≤ ∑ α, w225675 (Λ₁.part α (X (pos α))) := by
            unfold w178017.w889322.v749107
            exact w959298.w954858 w _ _
        _ ≤ ∑ _α : κ, w465045 ^ 2 := Finset.sum_le_sum fun α _ => w998640 α
        _ = Fintype.card κ * w465045 ^ 2 := by simp
        _ ≤ w465045 * w465045 ^ 2 := mul_le_mul_of_nonneg_right K.card (by positivity)
        _ = w465045 ^ 3 := by ring
    obtain ⟨Λ', w575759, -⟩ := K.good ν w340002 pos hG.inj hpos
    have e' : Λ'.v749107 X = K.U.w978769 (fun α => w340002 (pos α)) hpos (fun α => X (pos α)) := w575759 X w437185
    have w313712 : (1 : ℝ) ≤ w998438 p := one_le_pow₀ (by exact_mod_cast (le_trans one_le_two hP2))
    have hUs : ∀ α, w849085 sc.n (w564402 g (K.iA α) (w998438 p)) ∧ g.w616240 (w564402 g (K.iA α) (w998438 p)) ∧
        ∀ m μ, w564402 g (K.iA α) (w998438 p) m μ ≤ 1 := fun α => by
      obtain ⟨-, h1, h2, -⟩ := w962778 g (K.iA α) w313712
      exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => h1.2.2.2 m (le_trans sc.w098468 hm)⟩,
        w061660 g (K.w531057 α), h2⟩
    have h0 : w849085 sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.w616240 (0 : ℕ → ℝ → ℝ≥0) ∧
        ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
      ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
    have w171476 : ∀ i, w849085 sc.n (w178017.w140335 pos σ (fun α => w564402 g (K.iA α) (w998438 p)) i) ∧
        g.w616240 (w178017.w140335 pos σ (fun α => w564402 g (K.iA α) (w998438 p)) i) ∧
        ∀ m μ, w178017.w140335 pos σ (fun α => w564402 g (K.iA α) (w998438 p)) i m μ ≤ 1 := by
      intro i
      unfold w178017.w140335
      split_ifs
      · rw [Function.extend_def]
        split_ifs
        · exact hUs _
        · exact h0
      · exact h0
    have hG' : w896872 K w340002 (w178017.w140335 pos σ fun α => w564402 g (K.iA α) (w998438 p)) Λ' X pos ω W :=
      { w884194 := le_rfl
        w033691 := ⟨w171476, hG.w033691.2⟩
        card := hG.card
        w297900 := hG.w297900
        w077418 := by
          rw [e']
          have h3 := w603083 (K.U.w978769 (fun α => w340002 (pos α)) hpos (fun α => X (pos α)))
          calc w225675 (K.U.w978769 (fun α => w340002 (pos α)) hpos (fun α => X (pos α))) ^ 2 ≤ (w465045 ^ 3) ^ 2 :=
                pow_le_pow_left₀ h3 w254702 2
            _ = w465045 ^ 6 := by ring
        inj := hG.inj
        w650407 := hG.w650407
        dvd := hG.dvd
        side := hG.side }
    obtain ⟨h1, h2, h3, -, h5, w911673⟩ :=
      hc₀ c hc cF hcF w sc g w465045 σ p κ K ν w340002 _ _ Λ' X pos ω W hG' k w554734 w628812 w012985 w074345 hBX w739831 w040574 w346359
    rw [← e']
    refine ⟨h1, h2, h3, h5, w911673, ?_⟩
    rw [(w405325.w194888 w.tov166225 p _).2, e']
    exact w254702

end w883580.Field.v690086.w993584.w198344
