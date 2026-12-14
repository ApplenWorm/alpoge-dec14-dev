module

public import P.M38209
import P.M63383

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {w914793 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)]

private theorem w638285 (C : w039973) (L : List (w048932 v297605)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.v959279 l) continuous_const

omit [DecidableEq V] in
private theorem w306362 (y : V → v297605) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem w668947 (y : V → v297605) (m : ℕ) (s : v810589 V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • w128345.w661848 y m s‖ ≤ 1 := by
  have hρ := w306362 y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (w867040 y s.1).trans (by gcongr; linarith)

private theorem w684526 {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (w860498 : M ≤ B) (hφ : φ * M ≤ D * B) (w018247 : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have w221587 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans w860498
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (w860498.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg w221587 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem w585006 {A f w938749 ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (w328243 : 8 * ε ≤ w938749) (hf : w938749 ≤ f)
    (he : e ≤ ε * A) (w681963 : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - w938749 + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left w328243 hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem w101044 (C : w039973) [Nonempty V] {T : (∀ v, w914793 v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → v297605) {ord : V → ℕ} {h : ℝ} (hh : w417749 T ord h) {w009972 c : ℝ} (w604525 : 0 < w009972)
    (w125360 : w739545 T y (C.F.val (w156992 T y) - w009972) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, w914793 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (w156992 (U ℓ) y) ≤ C.F.val (w156992 T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.w844658 y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases w264725 : ∀ ℓ ∈ S, U ℓ = 0
  · have := w128345.w449327 hT h0 hh hS fun ℓ hℓ x => by simpa [w264725 ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.w844658 y * Real.log 4 := mul_nonneg (w680041 y) (Real.log_nonneg (by norm_num))
  have w458178 : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.w844658 y * Real.log 4 ≤ C.F.val (w156992 T y) := by
    obtain ⟨ℓ, hℓ, w713276⟩ := by simpa only [not_forall] using w264725
    linarith [(hU ℓ hℓ).2.2 w713276, C.F.v479103 (w156992 (U ℓ) y), mul_le_of_le_one_left w458178.le hκ.2.le]
  obtain ⟨ε, hε, w677144, w328243⟩ : ∃ ε > 0, ε ≤ w009972 ∧ 8 * ε ≤ κ * η - Flat.w844658 y * Real.log 4 :=
    ⟨min w009972 ((κ * η - Flat.w844658 y * Real.log 4) / 8), lt_min w604525 (by linarith), min_le_left _ _,
      by linarith [min_le_right w009972 ((κ * η - Flat.w844658 y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.w883009 (w156992 T y) hε
  have hρ := w306362 y
  have hn₁ := w128345.w944204 (w914793 := w914793) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * w128345.w742698 w914793 Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * w128345.w742698 w914793 Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, w366876, w430840, hcov⟩ := w128345.w575774 h0 y hR hc (w638285 C L δ) (s := C.F.val (w156992 T y) - 2 * ε)
    (fun G hG => w125360 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, w463900⟩ := w128345.w198398 (Flat.w844658 (w128345.w661848 y m)) hε w430840 r
  obtain ⟨a, ha, w107972⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := w107972 C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have w860498 : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have w563615 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (v810589 V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast w171750 (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (v810589 V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have w846707 : 0 < t := by positivity
  obtain ⟨H, happ⟩ := w128345.w078030 (C.w475112 _ C.mem) hT h0 y hh hR hS hU w458178.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) w846707.le w463900 (w684526 (C := C₀) hM w860498 hφ (by positivity) (by positivity) w563615 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (w156992 T y) - 2 * ε)) _ _ S
    (Integral.w264436 fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ w457192 hT hθ)
    ((w356815.w189308 a i₀).v163401.v915263 (ha i₀).2) (w668947 y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le w563615 hn₁)) (w128345.w434804 a hr _) hS
    (fun G hG w932139 => by
      obtain ⟨i, hi⟩ := w107972 G ⟨hG, w932139⟩
      refine le_trans ?_ (C.w475112 G hG (w156992 (w264436 a) (w128345.w661848 y m)) t w846707.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.w072943 a _ i)) w846707.le) happ
  refine w585006 (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε w328243 hf ?_
    (e' := t * (Flat.w844658 (w128345.w661848 y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * w128345.w742698 w914793 Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (w680041 _)).trans (w463900 ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) w860498)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) w846707.le).trans_eq (by ring)

end w357961.v174784
