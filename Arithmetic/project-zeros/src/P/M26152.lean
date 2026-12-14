module

public import P.M75473
public import P.M71033
public import P.M07017
public import P.M26108
public import P.M64917
public import P.M20407
public import P.M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w609563

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

private theorem w931303 (g : w328301) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [w357961.w058570.v050755, w357961.w058570.v050755]
  exact (w.A.tow058570.w342734 g).dist_eq a b

private theorem w639561 {Δ : Type} {g : w328301} {I I' : Finset v642603} (hg : w617952 g I I')
    {Z : w131897 → Δ} (w512847 : DependsOn Z (I : Set v642603)) : DependsOn (w205776 g Z) (I' : Set v642603) := by
  obtain ⟨τ, hτ, -, w102701, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply w512847
  intro n hn
  rw [w063112.w807743, w063112.w807743]
  apply hω
  rw [← w102701, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

private theorem w979112 {Γ : Type} {Z : w131897 → Γ} {a : w.A.M.F} (h : w080701.v050344 Z a ∧ a.v463997 = 0) (c : ℝ≥0) :
    w080701.v050344 Z (c • a) ∧ (c • a).v463997 = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [w560912.w064075, h.2, mul_zero]

private theorem w592838 {I : Finset v642603} {a : w.A.M.F} (h : w964890 I a ∧ a.v463997 = 0) (c : ℝ≥0) :
    w964890 I (c • a) ∧ (c • a).v463997 = 0 :=
  ⟨(w070183 I).1.smul c a h.1, by rw [w560912.w064075, h.2, mul_zero]⟩

private theorem w264918 {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R D o : ℝ} (h : v542217 y R D o) {N : ℕ}
    (hN : 0 < N) (X₀ : w131897 → (Fin N → Γ)) (w640087 : w369767 X₀) (c : Fin N → ℝ≥0) (hc : ∀ i, c i ≤ 1) :
    ∃ X : w131897 → (Fin N → Γ), w369767 X ∧ ∃ u : Fin N → w.A.M.F, (∀ i, IsRat w.d (u i) R D) ∧
      dist (w381257 Finset.univ fun i => c i • u i) ((w889322.v361912 fun i => y.smul (c i)).Y X) ≤ Real.sqrt N * o := by
  have hU := (w834876 (E := fun i ω => X₀ ω i)).1 w640087
  have hX₁ : w369767 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
  obtain ⟨u₀, w407711, hd₀⟩ := h _ hX₁
  obtain ⟨I, hI⟩ := w407711.fin.w086469
  obtain ⟨I₂, hI₂⟩ := hX₁.1
  obtain ⟨σ, J, hσ, -, w513829⟩ := w046331.w137082 (I ∪ I₂) ∅
  have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
  have w512847 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset v642603) : Set v642603) := fun ω ω' h' =>
    hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
  have w422429 : ∀ i : Fin N, DependsOn (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set v642603) :=
    fun i => w639561 (hσ i) w512847
  have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => w513829 (Fin.val_injective.ne hij)
  have hX : w369767 fun ω (i : Fin N) => w205776 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
    (w834876 (E := fun (i : Fin N) => w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
      ⟨fun i => hX₁.w205776 (σ i), w063112.w902886 w422429 hJ'⟩
  have hU' := (w834876 (E := fun (i : Fin N) => w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).1 hX
  have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
    rw [← y.eqv (σ i) _ hX₁, w931303]
    exact hd₀
  have ho : 0 ≤ o := dist_nonneg.trans hd₀
  refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.w727006 w407711 (σ i), ?_⟩
  have hx : ∀ i : Fin N, w964890 (J i) (c i • σ i • u₀) ∧ (c i • σ i • u₀).v463997 = 0 := fun i =>
    w592838 ⟨w494930 fun a => w322504.w684433
      (w400859.w969117.w189988 (hσ i) hw₀ a), (IsRat.g w.w727006 w407711 (σ i)).mean⟩ (c i)
  have hx' : ∀ i : Fin N, w964890 (J i) (c i • y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ∧
      (c i • y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).v463997 = 0 := fun i =>
    w592838 ⟨v050344.w658189 (fun g hg => y.fix _ (hU'.1 i) g hg) (w422429 i), y.mean _ (hU'.1 i)⟩ (c i)
  have hb := w400859.w969117.w735197 hJ' hx hx'
  change dist (w381257 Finset.univ fun i => c i • σ i • u₀)
    (w381257 Finset.univ fun i => c i • y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ _
  have hsum : ∑ i, dist (c i • σ i • u₀) (c i • y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ^ 2 ≤
      N * o ^ 2 := by
    calc _ ≤ ∑ _i : Fin N, o ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [w903466.v039638]
          have h1 : (c i : ℝ) ≤ 1 := hc i
          have h2 := hdist i
          have h3 : 0 ≤ dist (σ i • u₀) (y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) := dist_nonneg
          have h4 : (c i : ℝ) * dist (σ i • u₀) (y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o :=
            le_trans (mul_le_of_le_one_left h3 h1) h2
          exact pow_le_pow_left₀ (mul_nonneg (c i).2 h3) h4 2
      _ = N * o ^ 2 := by simp
  calc _ ≤ |dist (w381257 Finset.univ fun i => c i • σ i • u₀)
        (w381257 Finset.univ fun i => c i • y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩))| := le_abs_self _
    _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
    _ = Real.sqrt N * o := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ho]

private theorem w862392 (l : Fin (w021946 β r + 1)) : w398373 β r l ≤ 1 := by
  unfold w398373
  apply div_le_one_of_le₀ _ (by positivity)
  have hl := l.isLt
  exact_mod_cast (show w021946 β r - (l : ℕ) + r ≤ w288658 β r by unfold w288658; omega)

private theorem w131576 {ι : Type} (s : Finset ι) : w381257 s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact w903466.w360789 0

private theorem w959838 {q : ℕ} [NeZero q] (y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q))
    (w842811 : w131897 → w502244.Box fun _ : w386538 Φ β r => q) (X : w131897 → (Fin (w021946 β r + 1) → w502244.Box fun _ : Φ × Fin (r + 1) => q))
    (hX : w369767 X) (g : w328301) (hg : w205776 g X = fun ω => w379188 q (w842811 ω)) :
    (v640107 (β := β) y).Y w842811 = g • (w889322.v361912 fun l => y.smul (w398373 β r l)).Y X := by
  rw [(w889322.v361912 fun l => y.smul (w398373 β r l)).eqv g X hX, hg]
  rfl

theorem w732161 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) {q : ℕ} [NeZero q]
    {y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)} {R D o : ℝ}
    (hR : ((w021946 β r : ℝ) + 1) * (R + 1) ≤ S₁)
    (hD : ((w021946 β r : ℝ) + 1) * D + ((w021946 β r : ℝ) + 1) * S₁ ^ 6 * Real.log S ≤ S) (h : v542217 y R D o) :
    v542217 (v640107 (β := β) y) (((w021946 β r : ℝ) + 1) * (R + δ))
      ((∑ l, (w398373 β r l : ℝ)) * D + ((w021946 β r : ℝ) + 1) * S₁ ^ 6 * Real.log S)
      (Real.sqrt ((w021946 β r : ℝ) + 1) * o + δ) := by
  intro w842811 w244328
  have hX' : w369767 fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) :=
    w723595 (v477383.w546029 _) w842811 w244328
  obtain ⟨X, hX, u, hu, hd⟩ := w264918 h (Nat.succ_pos _) _ hX' (fun l => w398373 β r l) w862392
  obtain ⟨g, hg⟩ := w369767.conj hX hX'
  obtain ⟨ω, hΛ⟩ := hr.w644784
  have hS := hr.w414919
  have hS₁ := hr.w890057
  have w648064 := hr.w163366
  have hS0 : (0 : ℝ) < S := by linarith
  have w807230 : (0 : ℝ) < S₁ := by linarith
  have w522544 : 0 ≤ δ := le_trans (by positivity) hr.w458423
  have w463900 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w221876 : 0 ≤ R := (hu 0).range.v827238 (w280452 w.A)
  set n : ℝ := (w021946 β r : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ w021946 β r)]
  have w203073 : ((Finset.univ : Finset (Fin (w021946 β r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hc1 : ∀ l, (w398373 β r l : ℝ) ≤ 1 := fun l => by exact_mod_cast w862392 l
  have hc0 : ∀ l, (0 : ℝ) ≤ w398373 β r l := fun l => (w398373 β r l).2
  have hnR : n * R + 1 ≤ S₁ := by nlinarith
  have hRS : R ≤ S := by nlinarith
  have w868476 : D ≤ S := by
    have w911673 : 0 ≤ n * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hcard : ((Finset.univ : Finset (Fin (w021946 β r + 1))).card : ℝ) ≤ S := by
    rw [w203073]; nlinarith
  have w386953 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le w807230 w648064) hr.w458423
  have w827815 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, w573381, w672845, -⟩ := w529899 w.w727006 ω hS w386953 hr.w922889 Finset.univ hcard
    (u := fun l => w398373 β r l • u l) (R := fun l => (w398373 β r l : ℝ) * R)
    (B := fun l => (w398373 β r l : ℝ) * D) (fun l _ => IsRat.smul w.w727006 (hu l) _)
    (fun l _ => le_trans (mul_le_of_le_one_left w221876 (hc1 l)) hRS)
    (fun l _ => by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact le_trans (mul_le_of_le_one_left hD0 (hc1 l)) w868476
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hc0 l) hD0.le) hS0.le) w827815
  have w591984 : ∑ l, (w398373 β r l : ℝ) * R ≤ n * R := by
    calc ∑ l, (w398373 β r l : ℝ) * R ≤ ∑ _l : Fin (w021946 β r + 1), R :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left w221876 (hc1 l)
      _ = n * R := by rw [Finset.sum_const, nsmul_eq_mul, w203073]
  have w999695 : 0 ≤ ∑ l, (w398373 β r l : ℝ) * R :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) w221876
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have w774704 : 2 * 10 ^ 5 * (∑ l, (w398373 β r l : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * (∑ l, (w398373 β r l : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨g • v, (IsRat.g w.w727006 w573381 g).mono ?_ ?_, ?_⟩
  · nlinarith
  · rw [w203073, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left w774704 (mul_nonneg (by linarith : (0 : ℝ) ≤ n) w463900)
    nlinarith
  · rw [w959838 y w842811 X hX g hg, w931303]
    have hN : Real.sqrt ((w021946 β r + 1 : ℕ) : ℝ) = Real.sqrt n := by rw [hn]; push_cast; ring_nf
    rw [hN] at hd
    calc _ ≤ dist v (w381257 Finset.univ fun l => w398373 β r l • u l) +
          dist (w381257 Finset.univ fun l => w398373 β r l • u l)
            ((w889322.v361912 fun l => y.smul (w398373 β r l)).Y X) := dist_triangle _ _ _
      _ ≤ δ + Real.sqrt n * o := add_le_add w672845 hd
      _ = Real.sqrt n * o + δ := by ring

theorem w304113 {q : ℕ} [NeZero q] (y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)) :
    w117493 (v640107 (β := β) y) ≤ Real.sqrt ((w021946 β r : ℝ) + 1) * w117493 y := by
  have hy0 : 0 ≤ w117493 y := by
    unfold w117493
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : w131897 → w502244.Box (fun _ : w386538 Φ β r => q), w369767 X
  · obtain ⟨w842811, w244328⟩ := hex
    have hX' : w369767 fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) :=
      w723595 (v477383.w546029 _) w842811 w244328
    have hU := (w834876 (E := fun l ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l)).1 hX'
    have hx : ∀ l : Fin (w021946 β r + 1),
        w080701.v050344 (fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l)
          (w398373 β r l • y.Y fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l) ∧
        (w398373 β r l • y.Y fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l).v463997 = 0 :=
      fun l => w979112 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (w021946 β r + 1),
        w080701.v050344 (fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l) (0 : w.A.M.F) ∧
        (0 : w.A.M.F).v463997 = 0 := fun l => ⟨fun g _ => w834850 g, w560912.w745794⟩
    have hb := (w128442 w.A hU.2 hx hx0).1
    rw [w131576] at hb
    rw [w865476 _ w842811 w244328]
    change w225675 (w381257 Finset.univ fun l => w398373 β r l • y.Y fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l) ≤ _
    have w220495 : ∀ l : Fin (w021946 β r + 1),
        dist (w398373 β r l • y.Y fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l) 0 ^ 2 ≤ w117493 y ^ 2 := by
      intro l
      have e1 : dist (w398373 β r l • y.Y fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l) 0 =
          (w398373 β r l : ℝ) * w117493 y := by
        rw [w865476 y _ (hU.1 l), ← w903466.w889675]
        rfl
      rw [e1]
      have h1 : (w398373 β r l : ℝ) ≤ 1 := by exact_mod_cast w862392 l
      have h2 : (w398373 β r l : ℝ) * w117493 y ≤ w117493 y := mul_le_of_le_one_left hy0 h1
      exact pow_le_pow_left₀ (mul_nonneg (w398373 β r l).2 hy0) h2 2
    have hsum : ∑ l : Fin (w021946 β r + 1),
        dist (w398373 β r l • y.Y fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l) 0 ^ 2 ≤
        ((w021946 β r : ℝ) + 1) * w117493 y ^ 2 := by
      calc _ ≤ ∑ _l : Fin (w021946 β r + 1), w117493 y ^ 2 := Finset.sum_le_sum fun l _ => w220495 l
        _ = ((w021946 β r : ℝ) + 1) * w117493 y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have w143865 : (0 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by positivity
    calc w225675 (w381257 Finset.univ fun l => w398373 β r l • y.Y fun ω => w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l)
        ≤ |dist (w381257 Finset.univ fun l => w398373 β r l • y.Y fun ω =>
            w379188 (Φ := Φ) (β := β) (r := r) q (w842811 ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt (((w021946 β r : ℝ) + 1) * w117493 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((w021946 β r : ℝ) + 1) * w117493 y := by rw [Real.sqrt_mul w143865, Real.sqrt_sq hy0]
  · have h0 : w117493 (v640107 (β := β) y) = 0 := by
      unfold w117493
      simp [hex]
    rw [h0]
    positivity

end w920300.v468098.w609563
