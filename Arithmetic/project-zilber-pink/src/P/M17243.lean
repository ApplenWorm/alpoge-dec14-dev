module
public import P.M91243
public import P.M26888
public import P.M71675
public import P.M91323
public import P.M18490
public import P.M07382
public import P.M63940
public import P.M46353
public import P.M73495
public import P.M85602
public import P.M59935
public import P.M14136
public import P.M20245
public import P.M25131
public import P.M68529
public import P.M61145
public import P.M01722
public import P.M38995
public import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w945040

variable {w : w178017 L} {sc : w816080} {g : w566519} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

def mono (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (h : c' ≤ c) (w813904 : 1 ≤ g.β * sc.T) :
    w646399 w sc g c' σ₀ σ₁ w743383 w700772 N w340002 :=
  { w696289 with
    w725041 := fun γ => ⟨by
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w813904 h
        have h2 := (w696289.w725041 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (w340002 γ), pow_nonneg (zero_le_one.trans w813904) c'], (w696289.w725041 γ).2⟩
    w868008 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.w487912]) h)
        (Nat.cast_nonneg _)).trans w696289.w868008.1, w696289.w868008.2⟩ }

def w880799 (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (h : c' ≤ c) (w813904 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (w250134 : w124944 (mono w696289 h w813904) F) : w124944 w696289 F :=
  { w250134 with }

theorem w889675 (W : w058570 L) (g : w328301) (y : W.M.F) : w225675 (g • y) = w225675 y := by
  have h := w058570.w808764 (A := W) g y y
  rw [w903466.w206583, w903466.w206583, ← w058570.v050755] at h
  exact (pow_left_inj₀ (w903466.w603083 _) (w903466.w603083 _) two_ne_zero).1 h

theorem w299942 {g : w566519} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν} {τ : L ≃ₐ[ℚ] L}
    {lo hi hi' : ℝ} (h : w440013 (g := g) a x y τ lo hi) (hh : hi ≤ hi') : w440013 (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, hD⟩ := h
  exact ⟨A, B, h1, h2, h3, h4, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1, fun w713276 =>
    ⟨((hD i).2.2.2 w713276).1, ((hD i).2.2.2 w713276).2.trans hh⟩⟩⟩

end w945040

set_option maxHeartbeats 800000 in
theorem v105279 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478), w257478 ≤ (sc.T ^ 5)⁻¹ →
      K.w702867 w340002 a → (Fintype.card ν : ℝ) ≤ w465045 ^ 4 →
    ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun o γ => X γ o) → w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → w465045 ^ 39 ≤ g.β → w440013 (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.v886155 (w340002 y) → (w340002 y : ℝ) * K.Γ ≤ w340002 x → (Fintype.card w.D : ℝ) * Real.log (w340002 x) ≤ w465045 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * w465045) →
      (w.v485645 p).b (Λ.v749107 X) (w349882 w p X pos s) ≤
        (w.v485645 p).b (Λ.v749107 X) (w349882 w p X (Function.update pos α₀ y) s) +
          16 * Real.log (g.β * w465045 ^ 61) * lam + g.β * w465045 ^ (-50 : ℤ) := by

  obtain ⟨cs, hcs⟩ := w222373 hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ w585771 hK hν X hX hΦ x y lo hi lam hxy hσ hβ w200351
    hlo hhi w605702 w910240 hQ w119461 pos hpos α₀ hα₀ hy s hs
  classical
  have w524411 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have w590516 : cs ≤ c := le_trans (le_max_right _ _) hc
  have w654594 := K.w654594
  have w533739 := K.w509209
  have w992857 : (1 : ℝ) ≤ w465045 := by linarith
  have w414016 := K.T_eq
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w874779 : sc.T ^ c ≤ g.β := w654594.1.2.2.2.1
  have w607208 : g.β⁻¹ ≤ sc.τ := w654594.1.1.2
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w815779 : ∀ γ, w369767 (X γ) := (w834876.1 hX).1
  have hXY : w369767 (v908891 (X x) (X y)) := w657994.w155375 X hX hxy
  have w110546 : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := (w.v072991 1).index_nonempty
    exact Fintype.card_pos
  have hP2 : 2 ≤ w147085 p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ w147085 p := by exact_mod_cast (by omega : 1 ≤ w147085 p)
  have w513159 : (w147085 p : ℝ) ^ Fintype.card w.D ≤ w465045 := K.w534064
  have w790002 : (w147085 p : ℝ) ≤ w465045 := (le_self_pow₀ hP1 (by omega)).trans w513159
  have w958299 : (Fintype.card w.D : ℝ) ≤ w465045 := by
    have h1 : (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ Fintype.card w.D ≤ (w147085 p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith
  have w769548 : (g.β * w465045) ^ 3 ≤ (K.Γ : ℝ) := K.w950682
  obtain ⟨w865456, w733688, -, w791214⟩ := w910240
  have w720649 : (K.Γ : ℝ) ^ 2 ≤ w340002 y := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero w865456) w733688
  have w965621 : g.β ≤ K.Γ := by
    have h1 : g.β ≤ g.β * w465045 := le_mul_of_one_le_right (by linarith) w992857
    have h2 : g.β * w465045 ≤ (g.β * w465045) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    linarith
  have w032021 : (1 : ℝ) ≤ K.Γ := w195375.trans w965621
  have w181971 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ w032021 (by norm_num)
  have w331395 : Real.log g.β ≤ sc.T := by
    have hy1 : (1 : ℝ) ≤ w340002 y := by linarith
    have h1 : Real.log g.β ≤ Real.log (w340002 y) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (w340002 y) ≤ (Fintype.card w.D : ℝ) * Real.log (w340002 y) :=
      le_mul_of_one_le_left (Real.log_nonneg hy1) (by exact_mod_cast w110546)
    have h3 : w465045 ≤ sc.T := by rw [w414016]; exact le_self_pow₀ w992857 (by norm_num)
    linarith
  have w894379 : (w340002 y : ℝ) * sc.T ^ c ≤ w340002 x := by
    have : (w340002 y : ℝ) * sc.T ^ c ≤ w340002 y * K.Γ := mul_le_mul_of_nonneg_left (w874779.trans w965621) (Nat.cast_nonneg _)
    linarith
  have w595624 : w147085 p ∣ w340002 y := by
    obtain ⟨k, hk⟩ := K.w329261
    have w532320 : k ≠ 0 := by
      rintro rfl
      have h1 : (K.Γ : ℝ) = 1 := by rw [hk]; simp
      have h2 : (100 : ℝ) ≤ g.β * w465045 := by nlinarith
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h3
      linarith
    exact ((dvd_pow_self _ w532320).trans (hk ▸ dvd_pow_self _ two_ne_zero)).trans w733688
  have w568160 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ w857782)
  obtain ⟨w696289, w886503⟩ := w323032.w908485 K hcF (by omega) hK (by linarith) hX hxy w894379 σ le_rfl w568160
    (w323032.w014982 w200351) (w323032.w150886 w200351 w857782 hlo le_rfl (Or.inr rfl)) (w323032.w667492 w200351)
  have w604271 := w886503
  obtain ⟨w822100, w467184, w681511, -, -, hSU, -, -⟩ := w604271
  let w250134 : w124944 w696289 ∅ := w945040.w880799 w696289 w590516 w320978
    (hcs w sc g (w178017.w451918.mono w w590516 w654594) _ Unit _ _ _ _ (w945040.mono w696289 w590516 w320978) ∅ (by simp)).some
  choose G w417284 w688451 w626430 using fun u : ℤ => w864223.w738202 w X hX hxy u
  let sh : ℤ → w131897 → w778835 w.D (w340002 x) := fun u => w.w425505 1 (X x) (fun o => (u : 𝓞 L) * w.w623945 1 (X y) o)
  let w247790 : ℤ → ∀ γ, w131897 → w778835 w.D (w340002 γ) := fun u => Function.update X x (sh u)
  have hGX : ∀ u γ, w205776 (G u) (X γ) = w247790 u γ := by
    intro u γ
    by_cases h : γ = x
    · cases h; simp [w247790, sh, w417284 u]
    · simp [w247790, Function.update_of_ne h, (w626430 u γ h).1]
  have hxs : ∀ u, G u • Λ.v749107 X = Λ.v749107 (w247790 u) := fun u => w864223.w827110 Λ X (w247790 u) w815779 (G u) (hGX u)
  let xs : ℕ → w.W.M.F := fun u => Λ.v749107 (w247790 u)
  have w893981 : w225675 (Λ.v749107 X) ≤ w465045 ^ 3 := by
    have w911673 : w225675 (Λ.v749107 X) ^ 2 ≤ (w465045 ^ 3) ^ 2 := by rw [← pow_mul]; exact hΦ
    exact (pow_le_pow_iff_left₀ (w903466.w603083 _) (by positivity) two_ne_zero).1 w911673
  have hxn : ∀ u, w225675 (xs u) ≤ w465045 ^ 3 := fun u => by
    show w225675 (Λ.v749107 (w247790 u)) ≤ _
    rw [← hxs u, w945040.w889675]; exact w893981
  have hunif : ∀ u, w369767 (sh u) := fun u => by show w369767 (w.w425505 1 (X x) _); rw [← w417284 u]; exact (w815779 x).w205776 _
  have w210116 : ∀ u : ℕ, w696289.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u =>
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) w696289.τ) (u : ℤ)
  have w423081 : ∀ u : ℕ, (u : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 →
      dist (((w250134.k : ℝ≥0))⁻¹ • (w250134.D.v565840.v892529 (((u : 𝓞 L) : L), 1)).w219048) (w696289.w056814.toNNReal • xs u) ≤
        g.β / sc.T ^ 9 := by
    intro u hu
    have hoff : ∀ v, w696289.τ • ((u : ℤ) : 𝓞 L) ≠ ((w250134.cN v : ℤ) : 𝓞 L) := by
      intro v; rw [w210116]; intro h
      have h1 := (w250134.w802241 v).2
      have h' : (u : ℤ) = w250134.cN v := by exact_mod_cast h
      omega
    have hh : Real.log (1 + NumberField.house ((((u : ℤ) : 𝓞 L)) : L)) ≤ sc.T ^ 2 := by
      have e : ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) := by simp
      rw [e, NumberField.house_intCast]
      simpa using w207960.w877953 w533739 w414016 w195375 w331395 hP1 w790002 (Nat.cast_nonneg u) hu
    have hpr : v780494 (fun o => w.w623945 1 (sh u) o ≠ w696289.V none o + ((u : ℤ) : 𝓞 L) * w696289.V (some (.inr w696289.j)) o) ≤
        sc.τ / 4 := by
      have e : (fun o => w.w623945 1 (sh u) o ≠ w696289.V none o + ((u : ℤ) : 𝓞 L) * w696289.V (some (.inr w696289.j)) o) =
          (fun o => w.w623945 1 (sh u) o ≠ w.w623945 1 (X x) o + ((u : ℤ) : 𝓞 L) * w.w623945 1 (X y) o) := by
        have w563843 : w696289.V none = w.w623945 1 (X x) := by rw [← w681511]; rfl
        have w332684 : w696289.V (some (.inr w696289.j)) = w.w623945 1 (X y) := by rw [← hSU]; rfl
        rw [w563843, w332684]
      rw [e]
      refine (w864223.w500728 w hXY (u : ℤ)).trans ?_
      have := (w207960.w547326 w533739 w414016 w524411 w874779 w607208 (by positivity) w958299 hP1 w790002 (Nat.cast_nonneg u) hu w769548
        (Nat.cast_nonneg _) hQ).1
      simpa using this
    have h := w250134.w414014 ((u : ℤ) : 𝓞 L) hoff hh (w.w623945 1 (sh u)) ((hunif u).1.comp (w136914 (w.v072991 1))) hpr (xs u)
      (w323032.w511693 K hK hX w886503 Λ (sh u) (hunif u))
    have e2 : (((w696289.τ • ((u : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((u : 𝓞 L) : L) := by rw [w210116]; simp
    rw [e2] at h
    exact h
  have hN1 : 1 ≤ w147085 p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange : ∀ f : w131897 → w637941 p.1.P, (∀ o, f o ∈ Set.range p.1.ι) →
      (Set.range f).ncard ≤ w147085 p ^ Fintype.card w.D := w864223.w690524 w p
  have w587115 : Real.log ((w147085 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ w465045 := by
    have h1 : Real.log ((w147085 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ Real.log w465045 :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < w147085 p ^ Fintype.card w.D)) (by push_cast; exact w513159)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < w465045 by linarith)
    linarith
  set z := w392675 w.W (fun α => w487558 p (X (pos α))) s with w287964
  have w138866 : w950391 w.tov166225 z := w788852.w055840 w p X hX pos hpos s
  have w815141 : w225675 z ≤ g.β * w465045 ^ 3 := by
    have h := w961043.w856787 (h := w.tov166225) (fun α => w487558 p (X (pos α)))
      (fun α => (w815779 _).1.comp (fun v => p.1.ι (w136914 (w.v072991 1) v))) hN1 (fun α => hrange _ fun o => ⟨_, rfl⟩) s
    have hsq : Real.sqrt (Real.log ((w147085 p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ w465045 := by
      have h1 : Real.log ((w147085 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ w465045 ^ 2 := w587115.trans (by nlinarith)
      calc Real.sqrt _ ≤ Real.sqrt (w465045 ^ 2) := Real.sqrt_le_sqrt h1
        _ = w465045 := Real.sqrt_sq (by linarith)
    have hsum : ∑ α, (s α : ℝ) * Real.sqrt (Real.log ((w147085 p ^ Fintype.card w.D : ℕ) : ℝ)) ≤
        ∑ _α : κ, g.β * w465045 * w465045 :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) hsq (Real.sqrt_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ w465045 := K.card
    calc w225675 z ≤ _ := h
      _ ≤ _ := hsum
      _ ≤ w465045 * (g.β * w465045 * w465045) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = g.β * w465045 ^ 3 := by ring
  obtain ⟨u₀, u₁, w496433, w036774, w407711, hu₁, w633877⟩ :=
    w178387.w677738 w696289 w250134 w654594 w524411 w465045 w414016 w533739 hβ w331395 p w790002 w467184 z w138866 w815141 xs w423081 hxn
  have w221721 : ∀ (γ : w328301) (u t : w.W.M.F),
      (w.v485645 p).b (γ • u) ((w.v485645 p).v885041 (γ • t)) = (w.v485645 p).b u ((w.v485645 p).v885041 t) := fun γ u t => by
    rw [w058570.v050755, w058570.v050755, w.tov166225.w275783 p γ t, w.tov166225.w115964 p γ u]
  have hvol : ∀ t : w.W.M.F, (w.v485645 p).w907786 ((w.v485645 p).v885041 t) = 0 := fun t => w528661.w247495 _ t
  have w683081 : ∀ (u t t' : w.W.M.F), w225675 u ≤ w465045 ^ 3 →
      (w.v485645 p).b u ((w.v485645 p).v885041 t) ≤ (w.v485645 p).b u ((w.v485645 p).v885041 t') + 2 * w465045 ^ 3 * dist t t' := by
    intro u t t' hu
    have h1 := (w.v485645 p).w388680 u (hvol t) (hvol t')
    have h2 := w528661.w995829 (w.v485645 p) t t'
    have h3 : 0 ≤ dist ((w.v485645 p).v885041 t) ((w.v485645 p).v885041 t') := dist_nonneg
    have h5 : w225675 u * dist ((w.v485645 p).v885041 t) ((w.v485645 p).v885041 t') ≤ w465045 ^ 3 * dist t t' :=
      mul_le_mul hu h2 h3 (by positivity)
    have w911673 := (abs_le.1 h1).2
    linarith
  let z₀ := w392675 w.W (fun α => w487558 p (w205776 (G u₀) (X (pos α)))) s
  let z₁ := w392675 w.W (fun α => w487558 p (w205776 (G u₁)⁻¹ (X (pos α)))) s
  let z₂ := w392675 w.W (Function.update (fun α => w487558 p (X (pos α))) α₀
    (fun o => w487558 p (X x) o - w487558 p (X y) o)) s
  have hz₀ : G u₀ • z = z₀ := w864223.w597915 w p (fun α => X (pos α)) (fun α => w815779 _) s (G u₀)
  have hz₁ : G u₁ • z₁ = z := by
    rw [w864223.w597915 w p _ (fun α => (w815779 _).w205776 _) s (G u₁)]
    simp only [w063112.w099624, z]
  set τ' : ℝ := (w465045 ^ 1000)⁻¹ with hτ'
  set w842049 : ℝ := ∑ α, (s α : ℝ) * (2 * w001460 τ' (Real.log ((w147085 p ^ Fintype.card w.D : ℕ) : ℝ))) with w668599
  have w753010 : 0 ≤ τ' := by positivity
  have w285096 : τ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w992857)
  have w069565 : ∀ u : ℤ, (u.natAbs : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 →
      v780494 (fun o => w.w623945 1 (w.w425505 1 (X x) (fun o => (u : 𝓞 L) * w.w623945 1 (X y) o)) o ≠
        w.w623945 1 (X x) o + (u : 𝓞 L) * w.w623945 1 (X y) o) ≤ τ' := fun u hu =>
    (w864223.w500728 w hXY u).trans (w207960.w547326 w533739 w414016 w524411 w874779 w607208 (by positivity) w958299 hP1 w790002
      (Nat.cast_nonneg _) hu w769548 (Nat.cast_nonneg _) hQ).2
  have w713276 : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have w451554 : ((u₀ : ℤ) : w637941 p.1.P) = 0 := by
    rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff (w637941 p.1.P) (w147085 p) u₀).2 (Nat.dvd_of_mod_eq_zero w496433)
  have w362888 : ((u₁ : ℤ) : w637941 p.1.P) = 1 := by
    rw [Int.cast_natCast, CharP.cast_eq_mod (w637941 p.1.P) (w147085 p) u₁, w036774, Nat.cast_one]
  have hd₀ : dist z₀ z ≤ w842049 := by
    refine w961043.w339229 (h := w.tov166225) _ _ (fun α => ((w815779 _).w205776 _).1.comp (fun v => p.1.ι (w136914 (w.v072991 1) v)))
      (fun α => (w815779 _).1.comp (fun v => p.1.ι (w136914 (w.v072991 1) v))) (fun α => hrange _ fun o => ⟨_, rfl⟩)
      (fun α => hrange _ fun o => ⟨_, rfl⟩) w753010 w285096 (fun α => ?_) s
    by_cases hα : α = α₀
    · subst hα
      rw [hα₀, w417284]
      refine (w357961.w080701.v724198.w344807 fun o ho heq => ho ?_).trans (w069565 u₀ (by simpa using w407711))
      show p.1.ι (w.w623945 1 _ o) = p.1.ι (w.w623945 1 (X x) o)
      rw [heq, map_add, map_mul, map_intCast, w451554, zero_mul, add_zero]
    · rw [(w626430 _ _ (w713276 α hα)).1, w357961.w080701.v724198.w206529 (fun o h => h rfl)]; exact w753010
  have w445449 : Loc (fun o => w487558 p (X x) o - w487558 p (X y) o) :=
    hXY.1.comp (fun v => p.1.ι (w136914 (w.v072991 1) v.1) - p.1.ι (w136914 (w.v072991 1) v.2))
  have w542852 : ∀ o, w487558 p (X x) o - w487558 p (X y) o ∈ Set.range p.1.ι := fun o => ⟨_, map_sub p.1.ι _ _⟩
  have hZ' : ∀ α, Function.update (fun α => w487558 p (X (pos α))) α₀ (fun o => w487558 p (X x) o - w487558 p (X y) o) α =
      if α = α₀ then (fun o => w487558 p (X x) o - w487558 p (X y) o) else w487558 p (X (pos α)) := fun α => by
    by_cases h : α = α₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hd₁ : dist z₁ z₂ ≤ w842049 := by
    refine w961043.w339229 (h := w.tov166225) _ _ (fun α => ((w815779 _).w205776 _).1.comp (fun v => p.1.ι (w136914 (w.v072991 1) v)))
      (fun α => ?_) (fun α => hrange _ fun o => ⟨_, rfl⟩) (fun α => hrange _ fun o => ?_) w753010 w285096 (fun α => ?_) s
    · rw [hZ']; split_ifs
      · exact w445449
      · exact (w815779 _).1.comp (fun v => p.1.ι (w136914 (w.v072991 1) v))
    · rw [hZ']; split_ifs
      · exact w542852 o
      · exact ⟨_, rfl⟩
    · by_cases hα : α = α₀
      · subst hα
        rw [hZ', if_pos rfl, hα₀, w688451, ← Int.cast_neg]
        have hw := w069565 (-(u₁ : ℤ)) (by simpa using hu₁)
        refine le_trans (w357961.w080701.v724198.w344807 ?_) hw
        intro o ho heq
        apply ho
        show p.1.ι (w.w623945 1 _ o) = p.1.ι (w.w623945 1 (X x) o) - p.1.ι (w.w623945 1 (X y) o)
        rw [heq, map_add, map_mul, map_intCast, Int.cast_neg, w362888]
        ring
      · rw [hZ', if_neg hα, (w626430 _ _ (w713276 α hα)).2, w357961.w080701.v724198.w206529 (fun o h => h rfl)]; exact w753010
  have w890221 : (w.v485645 p).b (Λ.v749107 X) ((w.v485645 p).v885041 z₂) ≤
      (w.v485645 p).b (Λ.v749107 X) (w349882 w p X (Function.update pos α₀ y) s) :=
    w472496.w492724 w p Λ X hX hxy w595624 pos hpos α₀ hα₀ hy s
  have w938564 : (w.v485645 p).b (Λ.v749107 X) (w349882 w p X pos s) ≤
      (w.v485645 p).b (xs u₀) ((w.v485645 p).v885041 z) + 2 * w465045 ^ 3 * dist z₀ z := by
    have e : (w.v485645 p).b (Λ.v749107 X) (w349882 w p X pos s) = (w.v485645 p).b (xs u₀) ((w.v485645 p).v885041 z₀) := by
      rw [← hz₀, show xs u₀ = G u₀ • Λ.v749107 X from (hxs u₀).symm, w221721]; rfl
    rw [e]; exact w683081 _ _ _ (hxn _)
  have w586911 : (w.v485645 p).b (xs u₁) ((w.v485645 p).v885041 z) ≤
      (w.v485645 p).b (Λ.v749107 X) ((w.v485645 p).v885041 z₂) + 2 * w465045 ^ 3 * dist z₁ z₂ := by
    have e : (w.v485645 p).b (xs u₁) ((w.v485645 p).v885041 z) = (w.v485645 p).b (Λ.v749107 X) ((w.v485645 p).v885041 z₁) := by
      rw [← hz₁, show xs u₁ = G u₁ • Λ.v749107 X from (hxs u₁).symm, w221721]
    rw [e]; exact w683081 _ _ _ w893981
  have w814361 : 0 ≤ g.β := by linarith
  have w404670 : 0 < w465045 := by linarith
  have w731726 : max w696289.D₁ 0 / g.β ≤ lam := by
    have w979931 := w945040.w299942 w200351 (le_max_left hi 0)
    have h := w323032.w696228 w886503 w979931 ⟨by linarith, le_max_right _ _⟩
    rw [w467184] at h
    have hm : max w696289.D₁ 0 ≤ g.β * max hi 0 := max_le h (mul_nonneg w814361 (le_max_right _ _))
    have hmax : max hi 0 ≤ lam := max_le hhi w605702
    rw [div_le_iff₀ (by linarith)]
    calc max w696289.D₁ 0 ≤ g.β * max hi 0 := hm
      _ ≤ g.β * lam := mul_le_mul_of_nonneg_left hmax w814361
      _ = lam * g.β := mul_comm _ _
  have w893652 : 0 ≤ w001460 τ' (Real.log ((w147085 p ^ Fintype.card w.D : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hk := w207960.w183099 w533739 (Real.log_nonneg (by exact_mod_cast hN1)) w587115 w753010 le_rfl
  have w132949 : 4 * w465045 ^ 3 * w842049 ≤ g.β * w465045 ^ (-50 : ℤ) / 2 := by
    have w300150 : 0 ≤ g.β * w465045 := mul_nonneg w814361 w404670.le
    have hsum : w842049 ≤ ∑ _α : κ, g.β * w465045 * (2 * (2 * (w465045 ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) (by linarith) (by linarith) w300150
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ w465045 := K.card
    have hpos : 0 ≤ g.β * w465045 * (2 * (2 * (w465045 ^ 375)⁻¹)) := mul_nonneg w300150 (by positivity)
    have h1 : w842049 ≤ w465045 * (g.β * w465045 * (2 * (2 * (w465045 ^ 375)⁻¹))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hκ hpos)
    have key : 32 * w465045 ^ 55 ≤ w465045 ^ 375 := by
      have h32 : (32 : ℝ) ≤ w465045 ^ 320 := le_trans (by norm_num : (32 : ℝ) ≤ 100)
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : 320 ≠ 0)).trans (pow_le_pow_left₀ (by norm_num) w533739 320))
      calc 32 * w465045 ^ 55 ≤ w465045 ^ 320 * w465045 ^ 55 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = w465045 ^ 375 := by ring
    have e1 : 4 * w465045 ^ 3 * (w465045 * (g.β * w465045 * (2 * (2 * (w465045 ^ 375)⁻¹)))) =
        16 * g.β * w465045 ^ 5 / w465045 ^ 375 := by field_simp; ring
    have e2 : g.β * w465045 ^ (-50 : ℤ) / 2 = g.β / (2 * w465045 ^ 50) := by
      rw [zpow_neg]; norm_cast; field_simp
    have h2 : 16 * g.β * w465045 ^ 5 / w465045 ^ 375 ≤ g.β / (2 * w465045 ^ 50) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key w814361
      calc 16 * g.β * w465045 ^ 5 * (2 * w465045 ^ 50) = g.β * (32 * w465045 ^ 55) := by ring
        _ ≤ g.β * w465045 ^ 375 := this
    calc 4 * w465045 ^ 3 * w842049 ≤ 4 * w465045 ^ 3 * (w465045 * (g.β * w465045 * (2 * (2 * (w465045 ^ 375)⁻¹)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e1
      _ ≤ _ := h2
      _ = _ := e2.symm
  have hL := w207960.w964647 w533739 w414016 w195375
  have hfin : 6 * Real.log (8 * g.β * sc.T ^ 2) * max w696289.D₁ 0 / g.β ≤ 16 * Real.log (g.β * w465045 ^ 61) * lam := by
    rw [mul_div_assoc]
    calc 6 * Real.log (8 * g.β * sc.T ^ 2) * (max w696289.D₁ 0 / g.β) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * lam :=
          mul_le_mul_of_nonneg_left w731726 (mul_nonneg (by norm_num) hL.1)
      _ ≤ 16 * Real.log (g.β * w465045 ^ 61) * lam := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL.2 hL.1 (by norm_num)) w605702
  have w976843 : 2 * w465045 ^ 3 * dist z₀ z ≤ 2 * w465045 ^ 3 * w842049 := mul_le_mul_of_nonneg_left hd₀ (by positivity)
  have w089973 : 2 * w465045 ^ 3 * dist z₁ z₂ ≤ 2 * w465045 ^ 3 * w842049 := mul_le_mul_of_nonneg_left hd₁ (by positivity)
  linarith only [w938564, w633877, w586911, w890221, hfin, w132949, w976843, w089973]

end w883580.Field.v690086.w993584
