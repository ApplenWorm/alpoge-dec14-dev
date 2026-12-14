module

public import P.M53181
public import P.M51484
public import P.M89128
public import P.M53512
public import P.M62570
public import P.M35487
public import P.M69938
public import P.M89410

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.v038025 (hH : w883580.Field.v690086.w416668 L) (hR : w597149 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * ∑ b, (R.L' p).v167553 (R.w147888 p.1 p.2 b) ≤
        w231743.D - R.r' * Real.log Q * w231743.a₀ * ∑ b, w917169 (Real.log w231743.x) (w231743.w664428 b) +
          Real.log Q / 2 * w231743.a₀ * (∑ ν : Fin w231743.N, ∑ τ,
            ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
          w231743.I * w231743.a₀ / (3 * Real.sqrt w231743.x) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c1, hW⟩ := w497097.w395860 hH β₀ A a K₀ Q cH
  obtain ⟨c2, hG⟩ := w497097.w607123 hH β₀ A a K₀ Q cH
  obtain ⟨w915672, hC⟩ := w497097.w237764 hH β₀ A a K₀ Q cH
  obtain ⟨w905775, hF⟩ := w497097.v169393 hH β₀ A a K₀ Q cH
  obtain ⟨w383179, hN⟩ := w497097.w652467 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w550517, hP⟩ := w497097.w872034 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max c1 c2) (max w915672 w905775)) (max (max w383179 w550517) 1), fun w402844 w380836 w908345 w066321 c B => ?_⟩
  simp only [max_le_iff] at w380836
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, w911673⟩, h7⟩ := w380836
  obtain ⟨x1, hx1⟩ := hW w402844 h1 w908345 w066321 c B
  obtain ⟨w838305, hx2⟩ := hG w402844 h2 w908345 w066321 c B
  obtain ⟨w862646, hx3⟩ := hC w402844 h3 w908345 w066321 c B
  obtain ⟨w023185, w501123⟩ := hF w402844 h4 w908345 w066321 c B
  obtain ⟨w330657, w238005⟩ := hN w402844 h5 w908345 w066321 c B
  obtain ⟨w291764, w273365⟩ := hP w402844 w911673 w908345 w066321 c B
  obtain ⟨w252284, w982738⟩ := w497097.w222444 (L := L) β₀ A a K₀ Q cH w908345 w402844 w066321 c B
  obtain ⟨w736149, w418287⟩ := w497097.w047038 (L := L) (w379801.w386260 (L := L)).choose β₀ A a K₀ Q cH w908345 w402844 w066321 c B
  refine ⟨max (max (max x1 w838305) (max w862646 w023185)) (max (max w330657 w291764) (max (max w252284 w736149) ((99 + 18 * Real.log Q) ^ 2))),
    fun w231743 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨w132172, w108158⟩, w462001, w158936⟩, ⟨w566024, w758776⟩, ⟨w374466, w891238⟩, w161701⟩ := hx
  obtain ⟨v, w573381, w247319⟩ := hx2 w231743 R w108158
  obtain ⟨X, w698149, w073787⟩ := R.w028976
  obtain ⟨w783857, hgq⟩ := w247319 X w698149 w073787
  obtain ⟨hcc, w173639⟩ := hx3 w231743 R w462001 v w573381 X w698149 w073787
  obtain ⟨hm1, w304552, w078760, w220255, hn1, -⟩ := w238005 w231743 R w566024 X w698149 w073787
  obtain ⟨yp, w989778, y2, ⟨hyp, w032931, w326064⟩, ⟨hyA, w218463, w450458⟩, ⟨hy2, w338511, w135605⟩⟩ := hx1 w231743 R w132172 X w698149 w073787
  exact w364976.w420825 w231743 R h7 w161701 (w418287 w231743 R w891238) (w982738 w231743 R w374466) R.w259077 R.w480389
    v X w698149 w783857 hgq hcc w173639 (w501123 w231743 R w158936 X w698149 w073787) hm1 w304552 w078760 (w220255 v w573381) hn1 (w273365 w231743 R w758776 v w573381 X w698149 w073787)
    yp w989778 y2 hyp w032931 w326064 hyA w218463 w450458 hy2 w338511 w135605

theorem w497097.w013594 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
    (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (hlo : 1 ≤ w231743.sc.lo) :
    Real.log w231743.q - w231743.sc.n * Real.log R.q₀ - 3 * Real.log w231743.sc.lo - Real.log Q ≤ R.r' * Real.log Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast R.w325845.pos
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
  have w971163 : (0 : ℝ) < w231743.sc.lo := by linarith
  have hq : (0 : ℝ) < w231743.q := by
    haveI := w231743.w107780
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := Real.log_le_log hq R.w241510.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  nlinarith [h1]

end w920300
