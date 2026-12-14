module

public import P.M38209
import P.M63383

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {w914793 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)]
  [∀ v, Fintype (Wo v)]

private theorem w638285 (C : w039973) (L : List (w048932 v297605)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le (Flat.v959279 l) continuous_const

private theorem w668947 (y : V → v297605) (m : ℕ) (s : v810589 V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • w128345.w661848 y m s‖ ≤ 1 := by
  have h : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (w867040 y s.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem w684526 {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (w860498 : M ≤ B)
    (hφ : φ * M ≤ D * B) (w018247 : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans w860498
  have w221587 : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg w018247 hM.le)
    (abs_nonneg C)) (mul_nonneg w221587 hn), mul_le_mul_of_nonneg_left hm (mul_nonneg w221587 hB),
    mul_le_mul_of_nonneg_left w860498 hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

private theorem w585006 {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (w041845 : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have w846707 : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) w041845)
  have hA : 0 < t * (ν * B) := mul_pos w846707 (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) w846707.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) w846707.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

theorem w101044 (C : w039973) [Nonempty V] {T : (∀ v, w914793 v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → v297605) {ord : V → ℕ} {h : ℝ} (hh : w417749 T ord h)
    {w009972 c : ℝ} (w604525 : 0 < w009972) (w125360 : w739545 T y (C.F.val (w156992 T y) - w009972) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, w914793 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (w156992 (U ℓ) y) ≤ C.F.val (w156992 T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.w844658 y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases w416294 : ∀ ℓ ∈ S, U ℓ = 0
  · linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R,
      w128345.w449327 hT h0 hh hS (b := b) fun ℓ hℓ x => by
        simpa [w416294 ℓ hℓ] using (hU ℓ hℓ).2.1 x]
  push_neg at w416294
  obtain ⟨w046085, w730413, hU₀⟩ := w416294
  by_contra hlt
  push_neg at hlt
  have hV := mul_nonneg (w680041 y) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have w458178 : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  have hf : κ * η - Flat.w844658 y * Real.log 4 ≤ C.F.val (w156992 T y) := by
    linarith [(hU w046085 w730413).2.2 hU₀, C.F.tov412880.v479103 (w156992 (U w046085) y),
      mul_le_mul_of_nonneg_right hκ.2.le w458178.le]
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min w604525 (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨w677144, w222114⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.w883009 (w156992 T y) hε
  have hn₁ : 1 ≤ w128345.w742698 w914793 Wo := w128345.w944204
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * w128345.w742698 w914793 Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * w128345.w742698 w914793 Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, w366876, w430840, hcov⟩ := w128345.w575774 h0 y hR hc (w638285 C L δ)
    (fun G hG => w125360 G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (w156992 T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, w478482, w816628, w923854, w463900⟩ :=
    w128345.w198398 (Flat.w844658 (w128345.w661848 y m)) hε w430840 r
  obtain ⟨a, ha, w519209⟩ := hcov ν w478482
  obtain ⟨i₀, -⟩ := w519209 C.F ⟨C.mem, fun l _ => by linarith⟩
  haveI : Nonempty (v810589 V m) := let v := Classical.arbitrary V
    ⟨⟨(fun _ => Fin.last m, v), fun ⟨q, hq⟩ =>
      Fin.castSucc_ne_last (q v) (by simpa [w306939] using congrFun hq v)⟩⟩
  obtain ⟨t, ht, w709570⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have w563615 : (1 : ℝ) ≤ ν := by exact_mod_cast w816628
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (v810589 V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast w171750 m
  obtain ⟨H, hH⟩ := w128345.w078030 (C.w475112 _ C.mem) hT h0 y hh hR hS hU w458178.le
    (Set.Ioo_subset_Icc_self hκ) (fun i => (ha i).1) ht.le w463900
    (w684526 (C := K₀) (n₁ := w128345.w742698 w914793 Wo) (a := h + Real.log R) (by positivity)
      (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) w563615 hσ (by linarith))
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast w923854.trans ν.le_succ)
  refine w585006 w709570 hM (by positivity) (by linarith) (by positivity) w563615 (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (w680041 _)).trans (w463900 ν le_rfl))
    (hK _ _ _ _ H S (by exact Integral.w264436 fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ w457192 hT hθ)
      (by exact (w356815.w189308 a i₀).v163401.v915263 (ha i₀).2)
      (fun u => by rw [w709570]; exact w668947 y m u)
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le w563615 hn₁))
      (w128345.w434804 a w923854 fun s => t • w128345.w661848 y m s) hS
      (fun G hG w932139 => ?_) hH)
  obtain ⟨i, hi⟩ := w519209 G ⟨hG, w932139⟩
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((C.w475112 G hG _ t ht.le).symm.trans_le (G.tov412880.w072943 a _ i))

end w357961.v174784
