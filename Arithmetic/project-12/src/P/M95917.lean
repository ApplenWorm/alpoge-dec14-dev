import P.M62012
import P.M43370
import P.M87874
import P.M30928

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w497490
open w357961 w357961.w560388 w357961.w560388.w779380
open w322504 v747052

namespace w983986
open w357961.w560388.w779380.w786309
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : w342987 dep)

theorem w607115 {t t' : w846893.v973332 dep → ℕ} (ht : t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ v205952 (w484530 S) (3 * S.P.Δ) S.P.Δ) : w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) ≤ w553964 (S.v382616 t') := by
  rw [v185704 (w738275 S)] at ht ht'
  have pos : ∀ β, 0 < w484530 S β := fun β => one_pos.trans_le (w738275 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.w460749 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.w856897 * w484530 S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, w400163 S, S.w360961, show S.P.N ≤ S.w856897 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.w856897 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem w131778 (a : ℝ) :
    ∑ t ∈ v205952 (w484530 S) a S.P.Δ, w553964 (S.v382616 t) = w553964 (S.m.a.G.v121055 (w114254 S a)) := by
  simpa only [top_inf_eq] using (w429242 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem w183798 : ∑ t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ, w553964 (S.v382616 t ⊓ S.v569334) ≤
    5 * Fintype.card (w846893.v973332 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  simp only [inf_comm _ S.v569334]
  rw [← w429242 S.w605820]
  refine le_trans (w168669 (inf_le_inf_left _ (S.m.a.G.w020777 ?_))) S.kernel
  intro d hd _ β
  linarith [(w918611 hd β).2, w400163 S, S.w360961, show S.P.N ≤ S.w856897 from Nat.le_ceil _]

theorem w911649 {a : ℝ} (ha : 0 ≤ a) : (v205952 (w484530 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (w846893.v973332 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 := by
  refine (w966599 (w738275 S) ha (by linarith [S.w360961])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (v258087 (by linarith [S.w360961]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.w641148]) (by linarith [v582706 S, w281221 S, S.ok.ε_pos])) S.w926815.le

theorem w689215 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (w846893.v973332 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 ≤
      (v205952 (w484530 S) a S.P.Δ).card := by
  refine le_trans ?_ (w435501 (w738275 S) ha (by linarith [S.w360961]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (w648329 _ (by linarith [S.w360961]) (by linarith [w421817 S])
    (by linarith [S.ok.w641148])) S.w926815.le

theorem w407111 {η : ℝ} (hη : η = (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε) :
    ∃ t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ, |w553964 (S.v382616 t) - S.P.r / S.w818240| ≤ 5 * η * (S.P.r / S.w818240) ∧
      w553964 (S.v382616 t ⊓ S.v569334) ≤ 5 * η * (S.P.r / S.w818240) := by
  have hΔ := S.w360961
  have hN := w400163 S
  have hb := v582706 S
  have hb₀ := w281221 S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 := mul_pos (pow_pos (by linarith) _) S.w926815
  have total : S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 * (S.P.r / S.w818240) =
      S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) := by field_simp [S.w926815.ne']
  have up : 1 + 2 * Fintype.card (w846893.v973332 dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (w846893.v973332 dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240) ≤ (v205952 (w484530 S) a S.P.Δ).card :=
    fun a ha => by linarith [w689215 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine w284972 (T₂ := v205952 (w484530 S) (3 * S.P.Δ) S.P.Δ) (m := fun t => w553964 (S.v382616 t))
    (k := fun t => w553964 (S.v382616 t ⊓ S.v569334)) hV (div_pos S.ok.r_pos S.w926815) (by linarith) (by linarith) hε
    (by linarith) (fun _ => w847496 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => w607115 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [w911649 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, w131778, hη]
    exact w805845 le_rfl (by linarith)
  · rw [total, w131778, hη]
    exact w313364 (by linarith) (by linarith)
  · rw [total]
    refine (w183798 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end w983986

theorem w544663 : w672865 := by
  intro ι _ _ dep S _
  show ∃ t, S.v893965 t (5 * (13 * (Fintype.card (w846893.v973332 dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := w983986.w407111 S rfl
  rw [w786309.v185704 (w786309.w738275 S)] at ht
  have back : S.w818240 * (S.P.r / S.w818240) = S.P.r := mul_div_cancel₀ _ S.w926815.ne'
  have bound : S.w818240 * (5 * ((13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε) * (S.P.r / S.w818240)) =
      5 * (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.w926815, back]
    exact mul_le_mul_of_nonneg_left mass S.w926815.le
  · exact (mul_le_mul_of_nonneg_left ker S.w926815.le).trans_eq bound

section w760293
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w412180 {S : w342987 dep} {t : w846893.v973332 dep → ℕ} {C₀ : ℝ} (h : S.v893965 t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem w420874 (S : w342987 dep) {Z : S.Ω.Sub Unit} (h : S.X.v129527 S.P ≤ Z) :
    w553964 (Z ⊓ S.X.M S.P) - w553964 (S.X.v436134 S.P) ≤ w553964 (S.m.lift Z) ∧
      w553964 (S.m.lift Z) ≤ w553964 (Z ⊓ S.X.M S.P) - w553964 (S.X.v436134 S.P) + 2 * S.P.ε * S.X.w702372 S.P := by
  have lower := S.m.w649978 Z
  have upper := S.m.w459166 Z
  rw [inf_eq_right.2 (S.w265151.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) ≤ S.P.ε * (2 * S.X.w702372 S.P) :=
    mul_le_mul (by nlinarith [w403251.w315521 S]) S.w797967
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.w360961]) _)) hε.le
  exact ⟨lower, by linarith⟩

theorem w313492 (S : w342987 dep) : S.X.w702372 S.P = w553964 (S.X.M S.P) - w553964 (S.X.v129527 S.P) := by
  rw [w207321.w702372, w919496.rel, inf_eq_right.2 S.w298902]
  rfl
end w760293

theorem w936789 : w938352 := by
  intro w361268 ι _ _ dep C₀ S _ t ht
  have count := w361268 dep
  have hC : 0 ≤ w929975 (Fintype.card (w846893.v973332 dep)) := by unfold w929975 w246706; positivity
  show |Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P| ≤
    2 * (w929975 (Fintype.card (w846893.v973332 dep)) + (1 + w929975 (Fintype.card (w846893.v973332 dep))) * |C₀| +
      10 * Fintype.card (w846893.v973332 dep)) * S.P.ε * S.X.w702372 S.P
  generalize w929975 (Fintype.card (w846893.v973332 dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := w412180 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.w391641
  have w919233 := w403251.w793685 S
  have hε := S.ok.ε_pos
  have hε₁ := w403251.w315521 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ w553964 (S.v382616 t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.w002451]
  set V := volume.real (w790592 (w846893.v973332 dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have w076856 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.w818240 * w553964 (S.v382616 t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.w818240 * w553964 (S.v382616 t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.w818240 * w553964 (S.v382616 t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * (S.P.ε * (2 * S.X.w702372 S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w919233 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have w926000 := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

theorem w681762 : w415613 := by
  intro w361268 ι _ _ dep C₀ S _ t ht
  have count := w361268 dep
  have hC : 0 ≤ w602260 (Fintype.card (w846893.v973332 dep)) := by unfold w602260 w246706; positivity
  show w553964 (⊤ : S.m.N.Sub Unit) - w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift (S.X.v129527 S.P) : S.m.N.Sub Unit) ≤
    (2 * (w602260 (Fintype.card (w846893.v973332 dep)) + 2 * |C₀| + 10 * Fintype.card (w846893.v973332 dep)) + 2) *
      S.P.ε * S.X.w702372 S.P
  generalize w602260 (Fintype.card (w846893.v973332 dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := w412180 ht
  have image := w403251.w992944 S t ht.high
  have top := (w420874 S (le_top (a := S.X.v129527 S.P))).2
  have w057773 := (w420874 S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.w298902] at w057773
  have l₂ := (abs_le.1 S.w391641).2
  have w919233 := w403251.w793685 S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have w062960 : 0 ≤ w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) := sub_nonneg.2 (w367611.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.w818240 * (w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (w790592 (w846893.v973332 dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low w062960
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * (S.P.ε * (2 * S.X.w702372 S.P)) := by gcongr
  linarith [w313492 S]

theorem w445424 : w015075 := by
  intro tot w708589 ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ w587588 (o097893 dep) C₀ := by unfold w587588 w602260 w246706; positivity
  show |w553964 (S.w626286 t Z) - (w553964 Z - w553964 (S.X.v129527 S.P))| ≤ (w491053 (o097893 dep) C₀ + w587588 (o097893 dep) C₀ + 2) * S.P.ε * S.X.w702372 S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have w938749 := w708589 dep C₀ S hS t ht
  have w800454 := w403251.w268034 S.v494687 ((S.v382616 t).pow _) (S.m.lift Z)
  have below := w367611.monotone (sup_le_sup_left (S.m.mono hO) (((S.v382616 t).pow _).w499642 S.v494687))
  have above := w367611.monotone (le_top (a := ((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift Z))
  obtain ⟨u₁, w188269⟩ := w420874 S (le_top (a := S.X.v129527 S.P))
  obtain ⟨z₁, z₂⟩ := w420874 S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ w188269
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [w814998] at w800454
  have pos : 0 ≤ w587588 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.w309776.le
  rw [w342987.w626286, abs_le]
  constructor <;> linarith [w313492 S]

end w439130.E.w497490
