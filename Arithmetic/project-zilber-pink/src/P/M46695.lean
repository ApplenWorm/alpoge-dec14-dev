module
public import P.M77087
public import P.M30952
public import P.M89851
public import P.M64791
public import P.M95638

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w496775 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W) (hp : 7 ≤ p)
    {η l : ℝ} (w458178 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) (w054873 : w080701.w247121 η l ⊆ Set.Ico 1 (p : ℝ))
    {U : ℝ → ℝ≥0} (hU : w485894 p U) (w721042 : ∀ μ, U μ ≤ 1) (w819670 : ∀ μ ∈ w080701.w247121 η l, U μ = 1) :
    ∃ w258151 γ₂ : ℝ → ℝ≥0, Measurable w258151 ∧ Measurable γ₂ ∧ (∀ μ, (w258151 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), w258151 μ - w080701.v384309 η l = w080701.v034202 η l μ) ∧
      ∀ e₁ e₂ : w131897 → ZMod p, w369767 (v908891 e₁ e₂) →
        w512847 p (fun i => ((w074350 i : ℕ) : ℤ)) (fun v => D.w173384 (l.toNNReal • U) fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod p) * e₂ ω) 6 =
          D.w173384 w258151 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ D.w173384 γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  classical
  have w945664 : w080701.lo η l = l * (1 - η / 4) := rfl
  have w679373 : w080701.v579514 η l = l * (1 + η / 2) := rfl
  have w475534 : w080701.lo η l < w080701.v579514 η l := by rw [w945664, w679373]; nlinarith
  have w206306 : 1 ≤ w080701.lo η l := by
    by_contra h
    push_neg at h
    have hx : (w080701.lo η l + min 1 (w080701.v579514 η l)) / 2 ∈ w080701.w247121 η l := by
      constructor
      · have := lt_min h w475534; linarith
      · have := min_le_right 1 (w080701.v579514 η l); have := lt_min h w475534; linarith
    have := (w054873 hx).1
    have := min_le_left 1 (w080701.v579514 η l)
    have := lt_min h w475534
    linarith
  have w050544 : w080701.v579514 η l ≤ p := by
    by_contra h
    push_neg at h
    have hx : (max (p : ℝ) (w080701.lo η l) + w080701.v579514 η l) / 2 ∈ w080701.w247121 η l := by
      constructor
      · have := max_lt h w475534; have := le_max_right (p : ℝ) (w080701.lo η l); linarith
      · have := max_lt h w475534; linarith
    have := (w054873 hx).2
    have := le_max_left (p : ℝ) (w080701.lo η l)
    have := max_lt h w475534
    linarith
  set N : Finset (OnePoint (ZMod p)) := w070878 p with hN
  set w215507 : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p)) with w940935
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p)) with w342257
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with w228540
  have hγ : w485894 p γ := hU.smul _
  have hcard : N.card = 3 := w714229.w296191 hp
  set a : ℝ → ℝ≥0 := w714229.hom (w714229.v929462 N) γ with w112074
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => w714229.hom (w714229.w938749 N w215507 t) γ with w749989
  have ha : w485894 p a := (w714229.w225868 N).w477045 hγ
  have hb : ∀ t, w485894 p (b t) := fun t => (w714229.w247593 N w215507 t).w477045 hγ
  have w718564 : ∀ μ, (γ μ : ℝ) ≤ l := by
    intro μ
    have h1 : (U μ : ℝ) ≤ 1 := by exact_mod_cast w721042 μ
    have h0 : (0 : ℝ) ≤ U μ := (U μ).2
    simp only [w228540, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - w964486 N (γ μ / μ.toNNReal)) / 2) +
        μ * (w714229.w938749 N w215507 t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hμ t
    simp only [Pi.add_apply, NNReal.coe_add, w112074, w749989, w714229.w296501 hμ.le,
      w714229.w236361, hcard]
    push_cast
    ring
  have w271308 : ∀ t ω, (w714229.w938749 N w215507 t ω : ℝ) ≤ w964486 N ω := by
    intro t ω
    unfold w714229.w938749
    split_ifs <;> simp
  have w411500 : ∀ ω : ℝ≥0, (w964486 N ω : ℝ) ≤ 3 * ω := by
    intro ω
    have := w714229.w412831 N ω
    rw [hcard] at this
    exact_mod_cast this
  have w011054 : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := by
    intro μ hμ
    rw [w714229.w190138 hμ.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := by
    intro t μ
    rcases le_or_gt μ 0 with hμ | hμ
    · have : μ.toNNReal = 0 := Real.toNNReal_of_nonpos hμ
      simp [w112074, w749989, w714229.hom, this]
      nlinarith
    · rw [hsum μ hμ t]
      have h1 := w271308 t (γ μ / μ.toNNReal)
      have h2 := w411500 (γ μ / μ.toNNReal)
      have h3 := w011054 μ hμ
      have h4 := w718564 μ
      have m1 := mul_le_mul_of_nonneg_left h1 hμ.le
      have w066881 := mul_le_mul_of_nonneg_left h2 hμ.le
      nlinarith
  refine ⟨a + b w215507, a + b t2, (ha.add (hb w215507)).1, (ha.add (hb t2)).1, fun μ => hbound w215507 μ,
    fun μ => hbound t2 μ, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hμ1, hμp⟩ := hμ
    have hμ0 : 0 < μ := by linarith
    have w573381 := hsum μ hμ0 w215507
    have w472615 := w011054 μ hμ0
    set ω : ℝ≥0 := γ μ / μ.toNNReal with hω
    have hθ : (w080701.v384309 η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ w080701.w247121 η l
    · have w568057 : U μ = 1 := w819670 μ hw
      have w500086 : (γ μ : ℝ) = l := by simp [w228540, w568057, Real.coe_toNNReal _ hl.le]
      have w281410 : μ * (ω : ℝ) = l := by rw [w472615, w500086]
      obtain ⟨hW, w402477⟩ := w509148 hp w458178 hη hl hw w281410
      rw [← hN] at hW w402477
      have w328243 : (w714229.w938749 N w215507 w215507 ω : ℝ) = w964486 N ω := by
        unfold w714229.w938749; rw [if_pos (w402477 w215507)]
      have w107972 : ((a + b w215507) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [w573381, w328243, ← hW]; ring
      obtain ⟨h1, h2⟩ := hw
      rw [w945664] at h1
      rw [w679373] at h2
      have m1 := mul_le_mul_of_nonneg_left hη hl.le
      have w112245 : w080701.v384309 η l ≤ (a + b w215507) μ := by
        rw [← NNReal.coe_le_coe, hθ, w107972]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub w112245, hθ, w107972]
      unfold w080701.v034202
      rw [Real.coe_toNNReal _ (by rw [w945664, w679373]; apply le_min <;> nlinarith), w945664, w679373,
        ← min_sub_sub_right]
      congr 1 <;> ring
    · have hψ : w080701.v034202 η l μ = 0 := by
        unfold w080701.v034202
        apply Real.toNNReal_of_nonpos
        simp only [w080701.w247121, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hψ]
      apply tsub_eq_zero_of_le
      rw [← NNReal.coe_le_coe, hθ, w573381]
      have hle := w227549 hp w458178 hη hl w206306 w050544 hμ1 hμp hw (ω := ω) (by rw [w472615]; exact w718564 μ)
      rw [← hN] at hle
      have h1 := w271308 w215507 ω
      have m1 := mul_le_mul_of_nonneg_left h1 hμ0.le
      nlinarith
  · have w833458 : ∀ i, w714229.v957874 (D.B (Function.Embedding.refl ℕ)) γ (w502244.v272779 p ((w074350 i : ℕ) : ℤ)) =
        D.w173384 γ fun ω => v724479 p 0 ω + ((w074350 i : ℕ) : ZMod p) * v724479 p 1 ω := by
      intro i
      have := w773173 D hγ ((w074350 i : ℕ) : ZMod p)
      simp only [w502244.v272779, Int.cast_natCast]
      exact this
    have h0 : ∀ u, u ≠ w215507 → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [w749989, w714229.hom]
      rw [(w714229.w876537 hp _).2 u hu1 hu2, mul_zero]
    have w721131 : w512847 p (fun i => ((w074350 i : ℕ) : ℤ))
        (fun v => D.w173384 γ fun ω => v724479 p 0 ω + ((w074350 v : ℕ) : ZMod p) * v724479 p 1 ω) 6 =
        D.w173384 (a + b w215507) (fun ω => v724479 p 0 ω + 6 * v724479 p 1 ω) ⊞₂
          D.w173384 (a + b t2) (fun ω => v724479 p 0 ω + 2 * v724479 p 1 ω) := by
      calc _ = v812354 p (w502244.v259673 p fun i => ((w074350 i : ℕ) : ℤ)) (w714229.v957874 (D.B (Function.Embedding.refl ℕ)) γ)
              (w502244.v272779 p 6) := w502244.w024930 w833458 6
        _ = v812354 p N (w714229.v957874 (D.B (Function.Embedding.refl ℕ)) γ) w215507 := by
              rw [w502244.w161903]; simp only [w502244.v272779, Int.cast_ofNat]; rfl
        _ = w714229.w344779 (D.B (Function.Embedding.refl ℕ)) N w215507 γ := w714229.w704595 _ N w215507 hγ
        _ = w714229.field (D.B (Function.Embedding.refl ℕ)) a b := rfl
        _ = w714229.v957874 (D.B (Function.Embedding.refl ℕ)) (a + b w215507) w215507 ⊞₂
              w714229.v957874 (D.B (Function.Embedding.refl ℕ)) (a + b t2) t2 :=
            (w714229.w117456 N w215507 hγ).w609085 _ (w714229.w374657 hp) h0
        _ = _ := congrArg₂ (· ⊞₂ ·) (w773173 D (ha.add (hb w215507)) 6) (w773173 D (ha.add (hb t2)) 2)
    intro e₁ e₂ he
    obtain ⟨g, hg1, hg2⟩ := w369767.w058781 w822444 he
    have h1 : ∀ ω, v724479 p 0 (g.1.symm ω) = e₁ ω := fun ω => congrFun hg1 ω
    have h2 : ∀ ω, v724479 p 1 (g.1.symm ω) = e₂ ω := fun ω => congrFun hg2 ω
    have w706694 : ∀ {γ' : ℝ → ℝ≥0}, w485894 p γ' → ∀ c : ZMod p,
        g • D.w173384 γ' (fun ω => v724479 p 0 ω + c * v724479 p 1 ω) = D.w173384 γ' (fun ω => e₁ ω + c * e₂ ω) := by
      intro γ' hγ' c
      rw [D.eqv γ' hγ' g _ (w418397 c)]
      congr 1
      funext ω
      simp only [w205776, Function.comp_apply, h1, h2]
    have w046396 : ∀ y z : W.M.F, g • (y ⊞₂ z) = g • y ⊞₂ g • z := fun y z => W.w648701 g y z
    have key := congrArg (fun y => g • y) w721131
    beta_reduce at key
    have e1 : (fun v => g • (D.w173384 γ fun ω => v724479 p 0 ω + ((w074350 v : ℕ) : ZMod p) * v724479 p 1 ω)) =
        fun v => D.w173384 γ fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod p) * e₂ ω := funext fun v => w706694 hγ _
    rw [w832994 (w085346 hp) g, e1, w046396, w706694 (ha.add (hb w215507)), w706694 (ha.add (hb t2))] at key
    exact key

end w883580
