import P.M17190
import P.M48247
import P.M26076
import P.M56771

namespace w439130.w705092.v262492

open Filter Topology
open w806877 w235010 w051322

private theorem w788037 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem w446926 {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l Q : ℝ}
    (hE : ∀ l' > (0 : ℝ), ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l' →
      |v (l' • x + z) - l' ^ (n + 1) * v x - l' ^ n * D z| ≤ δ * l' ^ n * ‖z‖)
    (hδ : 0 < δ) (hl : 0 < l) (he : ‖e‖ ≤ 1) (hQ : ‖k‖ + ‖q‖ ≤ Q) (w573582 : 1 + c + Q ≤ r * l)
    (w446436 : y = l • x + e) {m : ℕ} (hm : 1 ≤ m) :
    v (k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q) ≤
      (m : ℝ) ^ n * m * (l * l ^ n * v x) + (m : ℝ) ^ n * l ^ n * ((m : ℝ) *
        (D e + c * D (Pi.single 0 1)) + (D k - D q)) +
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have w307765 : 0 ≤ Q := (by positivity : (0 : ℝ) ≤ ‖k‖ + ‖q‖).trans hQ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 (c : ℝ) : Fin 3 → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + c := by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hc0]; linarith
  have hz : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ (m : ℝ) * (1 + c + Q) := by
    calc _ ≤ ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ))‖ + ‖k - q‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (1 + c) + Q * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        linarith [norm_sub_le k q]
      _ ≤ (m : ℝ) * (1 + c) + Q * m := by gcongr
      _ = (m : ℝ) * (1 + c + Q) := by ring
  have hzr : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ r * (m * l) := by
    refine hz.trans ?_
    calc (m : ℝ) * (1 + c + Q) ≤ m * (r * l) := mul_le_mul_of_nonneg_left w573582 hm0.le
      _ = r * (m * l) := by ring
  have h2 := (abs_le.1 (hE (m * l) (mul_pos hm0 hl) _ hzr)).2
  rw [show ((m : ℝ) * l) • x + ((m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)) =
      k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q by subst w446436; simp only [mul_smul, smul_add]; abel] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, w788037 D 0 (c : ℝ)] at h2
  rw [mul_pow, mul_pow, pow_succ, pow_succ] at h2
  have h3 : δ * ((m : ℝ) ^ n * l ^ n) * ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private theorem w453280 {n : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l : ℝ}
    (w076789 : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    (hδ1 : δ ≤ 1) (w239942 : 1 ≤ l) (w573582 : 2 ≤ r * l) (he : ‖e‖ ≤ 1) (w446436 : y = l • x + e)
    (w965019 : 2 * ‖D‖ + 2 < l * v x) :
    0 < v (y - Pi.single 0 l⁻¹) := by
  have w308160 : 0 < l := by linarith
  have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 l⁻¹ : Fin 3 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.2 w308160)]
        have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w239942
        linarith
      _ = 2 := by norm_num
  have h1 := (abs_le.1 (w076789 _ (hz.trans w573582))).1
  rw [show l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ by rw [w446436]; abel, pow_succ] at h1
  have h2 : |D (e - Pi.single 0 l⁻¹)| ≤ ‖D‖ * ‖e - Pi.single 0 l⁻¹‖ := by
    have h := D.le_opNorm (e - Pi.single 0 l⁻¹)
    rwa [Real.norm_eq_abs] at h
  have h3 : 0 ≤ ‖e - Pi.single 0 l⁻¹‖ := norm_nonneg _
  have hL : 0 < l ^ n := pow_pos w308160 n
  have hG : 0 ≤ ‖D‖ := norm_nonneg D
  have p1 : 0 ≤ l ^ n * (D (e - Pi.single 0 l⁻¹) + ‖D‖ * ‖e - Pi.single 0 l⁻¹‖) :=
    mul_nonneg hL.le (by linarith [neg_abs_le (D (e - Pi.single 0 l⁻¹))])
  have p2 : δ * ‖e - Pi.single 0 l⁻¹‖ ≤ 1 * 2 := by
    rcases le_or_gt 0 δ with hδ | hδ
    · exact mul_le_mul hδ1 hz h3 zero_le_one
    · have := mul_nonpos_iff.2 (Or.inr ⟨hδ.le, h3⟩); linarith
  have w042049 : 0 ≤ l ^ n * (2 - δ * ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg hL.le (by linarith)
  have w182631 : 0 ≤ l ^ n * ‖D‖ * (2 - ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg (by positivity) (by linarith)
  have w682313 : 0 < l ^ n * (l * v x - 2 * ‖D‖ - 2) := mul_pos hL (by linarith)
  linarith

private theorem w517071 {n c m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {F R V l L w090496 w586492 w861256 w802580 h A w277002 δ G Q C1 w171972 : ℝ}
    (hδ1 : δ ≤ 1) (w831488 : 1 ≤ L) (w736210 : 0 ≤ G) (w307765 : 0 ≤ Q) (w240611 : 0 ≤ C1) (w582607 : 0 ≤ w171972)
    (w974735 : F * R ≤ (m : ℝ) ^ n * m * (l * L * V) + (m : ℝ) ^ n * L * ((m : ℝ) * (w090496 + c * w586492) + (w861256 - w802580)) +
      δ * ((m : ℝ) ^ n * L) * ((m : ℝ) * (1 + c + Q)) + δ)
    (w800715 : (m : ℝ) ^ (n + 1) * h - A * m ^ n * w277002 ≤ F * R)
    (hlo : L * (c * w586492 - C1 * δ) ≤ h - l * L * V - L * w090496)
    (w055743 : |w277002 - L * w586492| ≤ L * (w171972 * δ)) (hg0 : |w586492| ≤ G) (w649193 : w861256 - w802580 ≤ G * Q) :
    |F * R - (m : ℝ) ^ (n + 1) * h| ≤ L * ((n : ℝ) ^ n * |A| * (G + w171972) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) := by
  have w293533 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hP0 : 0 ≤ (m : ℝ) ^ n := by positivity
  have hP : (m : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hmn' n
  have w022361 : (m : ℝ) ^ n * m ≤ (n : ℝ) ^ n * n := mul_le_mul hP hmn' (by linarith) (by positivity)
  rw [pow_succ] at w800715
  rw [pow_succ (m : ℝ), pow_succ (n : ℝ), abs_le]
  constructor
  · have v2 : |w277002| ≤ L * (G + w171972) := by
      have h1 : |L * w586492| ≤ L * G := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
        exact mul_le_mul_of_nonneg_left hg0 (by linarith)
      have h2 : L * (w171972 * δ) ≤ L * w171972 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right w582607 hδ1) (by linarith)
      have h3 := abs_sub_abs_le_abs_sub w277002 (L * w586492)
      linarith
    have v1 : |A * (m : ℝ) ^ n * w277002| = |A| * (m : ℝ) ^ n * |w277002| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    have v3 : |A| * (m : ℝ) ^ n * |w277002| ≤ |A| * (n : ℝ) ^ n * (L * (G + w171972)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg A)) v2 (abs_nonneg _) (by positivity)
    have w490815 := le_abs_self (A * (m : ℝ) ^ n * w277002)
    have w269817 : 0 ≤ L * ((n : ℝ) ^ n * G * Q) := by positivity
    have v6 : 0 ≤ L * ((n : ℝ) ^ n * n * C1) := by positivity
    have w623771 : 0 ≤ L * ((n : ℝ) ^ n * n * (1 + c + Q)) := by positivity
    linarith
  · have u1 : 0 ≤ (m : ℝ) ^ n * m * (h - l * L * V - L * w090496 - L * (c * w586492 - C1 * δ)) :=
      mul_nonneg (by positivity) (by linarith)
    have w780697 : 0 ≤ (m : ℝ) ^ n * L * (G * Q - (w861256 - w802580)) := mul_nonneg (by positivity) (by linarith)
    have w991243 : 0 ≤ ((n : ℝ) ^ n - (m : ℝ) ^ n) * L * G * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) w736210) w307765
    have u4 : 0 ≤ (m : ℝ) ^ n * m * L * C1 * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have w801816 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * C1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) w240611
    have w287050 : 0 ≤ (1 - δ) * ((m : ℝ) ^ n * m) * L * (1 + c + Q) := mul_nonneg (by positivity) (by positivity)
    have w886201 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * (1 + c + Q) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have w976103 : 0 ≤ L * ((n : ℝ) ^ n * |A| * (G + w171972)) := by positivity
    linarith

private theorem w403985 {n : ℕ} {w523590 F w145145 S w271790 Pm L K' A' w091031 w861256 w802580 δ h w588463 l V w090496 w586492 c C1 w171972 Q : ℝ}
    (hF : F = (n + 1) * w523590) (hFn : 0 < w523590) (w906346 : 0 ≤ w145145) (w831488 : 1 ≤ L) (hδ : 0 < δ) (w022361 : 0 ≤ Pm)
    (hMp : 0 ≤ w271790) (hA' : A' = L * K' / F)
    (w782524 : w145145 * ((w091031 / (n + 1) - δ) / 2) - 2 ^ n * A' * S ≤ w588463 - Pm * w271790 * h / F)
    (hR1 : F * w588463 ≤ Pm * w271790 * (l * L * V) + Pm * L * (w271790 * (w090496 + c * w586492) + (w861256 - w802580)) +
      δ * (Pm * L) * (w271790 * (1 + c + Q)) + δ)
    (hlo : L * (c * w586492 - C1 * δ) ≤ h - l * L * V - L * w090496)
    (w777486 : L * w861256 - L * (3 * Q * w171972 * δ) ≤ w091031) :
    w523590 / 2 * w145145 * w861256 - 2 ^ n * K' * S ≤ Pm * (w861256 - w802580) + δ * (Pm * w271790 * C1 + Pm * (w271790 * (1 + c + Q)) + 1 +
      w523590 * w145145 * (3 * Q * w171972) / 2 + F * w145145 / 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have m1 := mul_le_mul_of_nonneg_left w782524 hF0.le
  have e1 : F * (w145145 * ((w091031 / (n + 1) - δ) / 2) - 2 ^ n * A' * S) =
      w523590 * w145145 * w091031 / 2 - F * w145145 * δ / 2 - 2 ^ n * (L * K') * S := by
    rw [hA', hF]; field_simp
  have e2 : F * (w588463 - Pm * w271790 * h / F) = F * w588463 - Pm * w271790 * h := by field_simp
  have w247127 : 0 ≤ Pm * w271790 * (h - l * L * V - L * w090496 - L * (c * w586492 - C1 * δ)) :=
    mul_nonneg (mul_nonneg w022361 hMp) (by linarith)
  have w187560 : 0 ≤ w523590 * w145145 / 2 * (w091031 - (L * w861256 - L * (3 * Q * w171972 * δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have w850106 : 0 ≤ δ * (L - 1) * (1 + F * w145145 / 2) := mul_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
  have key : L * (w523590 / 2 * w145145 * w861256 - 2 ^ n * K' * S) ≤ L * (Pm * (w861256 - w802580) + δ * (Pm * w271790 * C1 +
      Pm * (w271790 * (1 + c + Q)) + 1 + w523590 * w145145 * (3 * Q * w171972) / 2 + F * w145145 / 2)) := by
    linarith only [m1, e1, e2, hR1, w247127, w187560, w850106]
  exact le_of_mul_le_mul_left key (by linarith)

private theorem w578903 {k b g : Fin 3 → ℝ} {L ε : ℝ} (hb : ∀ i, |b i - L * g i| ≤ ε) :
    L * ∑ i, k i * g i - 3 * ‖k‖ * ε ≤ k ⬝ᵥ b := by
  have w220495 : ∀ i, L * (k i * g i) - ‖k‖ * ε ≤ k i * b i := by
    intro i
    have h2 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
    have h3 : |k i * (b i - L * g i)| ≤ ‖k‖ * ε := by
      rw [abs_mul]; exact mul_le_mul h2 (hb i) (abs_nonneg _) (norm_nonneg _)
    have h4 := neg_abs_le (k i * (b i - L * g i))
    have h5 : k i * (b i - L * g i) = k i * b i - L * (k i * g i) := by ring
    linarith
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [w220495 0, w220495 1, w220495 2]
private theorem w705692 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (k : Fin 3 → ℝ) :
    D k = ∑ i, k i * D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single k]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => w788037 D i (k i)

private theorem w177078 (hdiff : w385263) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η)
    {G Q C1 w171972 K' : ℝ} (hG : G = ‖fderiv ℝ v x‖) (hQ : Q = ‖k‖ + ‖q‖) (w821773 : C1 = (1 + c) * (G + 4))
    (w221389 : w171972 = 2 + c + C1) (hK' : K' = (n : ℝ) ^ n * |A| * (G + w171972) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k - 2 ^ n * K' * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤
      ((M : ℝ) + 1) ^ n * (fderiv ℝ v x k - fderiv ℝ v x q) + δ * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * w171972) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by
  set D := fderiv ℝ v x with hD
  have w736210 : 0 ≤ G := hG ▸ norm_nonneg _
  have w307765 : 0 ≤ Q := by rw [hQ]; positivity
  have w240611 : 0 ≤ C1 := by rw [w821773]; positivity
  have w582607 : 0 ≤ w171972 := by rw [w221389]; positivity
  obtain ⟨r, hr, hE⟩ := w732059 hd hom hδ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min r 1 / 2 := ⟨_, rfl⟩
  have w551961 : 0 < τ := by rw [hτ]; exact half_pos (lt_min hr one_pos)
  obtain ⟨l, hl⟩ : ∃ l : ℝ,
      l = max (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)) + 1 := ⟨_, rfl⟩
  have w388882 := le_max_left (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have w188816 := le_max_right (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have w084372 := le_max_left (1 : ℝ) (1 / (τ * δ))
  have w952058 := le_max_right (1 : ℝ) (1 / (τ * δ))
  have w023694 := le_max_left (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have w020573 := le_max_right (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have w239942 : 1 ≤ l := by rw [hl]; linarith only [w388882, w084372]
  have w308160 : 0 < l := by linarith
  have w381090 : 1 ≤ min r 1 / 2 * l * δ := by
    rw [← hτ]
    have h1 : 1 / (τ * δ) < l := by rw [hl]; linarith only [w388882, w952058]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith only [h1]
  have w573582 : 2 * (1 + c + Q) ≤ r * l := by
    have h1 : 2 * (1 + c + Q) / r < l := by rw [hl]; linarith only [w188816, w023694]
    rw [div_lt_iff₀ hr] at h1
    linarith only [h1]
  have w965019 : 2 * ‖D‖ + 2 < l * v x := by
    have h1 : (2 * G + 2) / v x < l := by rw [hl]; linarith only [w188816, w020573]
    rw [div_lt_iff₀ hx] at h1
    rw [← hG]
    linarith only [h1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℤ, w = fun i => ⌈l * x i⌉ := ⟨_, rfl⟩
  have hy : ‖(fun i => (w i : ℝ)) - l • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [hw, Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (l * x i), Int.ceil_lt_add_one (l * x i)]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = (fun i => (w i : ℝ)) - l • x := ⟨_, rfl⟩
  have w446436 : (fun i => (w i : ℝ)) = l • x + e := by rw [he]; abel
  rw [← he] at hy
  have w682870 : 2 ≤ r * l := by linarith only [w573582, w307765, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos := w453280 (hE l w308160) hδ1 w239942 w682870 hy w446436 w965019
  obtain ⟨h, h', b', b, hb1, hb2, w924906, w604278, h5⟩ := H w l⁻¹ (inv_pos.2 w308160) hpos
  obtain ⟨hlo, -, w521748⟩ := w724810 (n := n) hδ hδ1 hr w239942 w381090 (by linarith only [w573582, w307765])
    (hE l w308160) (by rw [← he]; exact hy) hb1 hb2 w924906 w604278
  rw [← he, pow_succ', ← hG, ← w821773] at hlo
  rw [← hG, ← w821773, ← w221389] at w521748
  obtain ⟨R, w533920, hRb, w797648⟩ := h5 (M + 1) δ hδ
  have w227398 : ‖k‖ + ‖q‖ ≤ Q := hQ.ge
  have w496261 : 1 + c + Q ≤ r * l := by linarith only [w573582, w307765, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have w649193 : D k - D q ≤ G * Q := by
    have h1 : |D (k - q)| ≤ ‖D‖ * ‖k - q‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm (k - q)
    have h2 : ‖k - q‖ ≤ Q := (norm_sub_le k q).trans w227398
    rw [map_sub, ← hG] at h1
    have := mul_le_mul_of_nonneg_left h2 w736210
    linarith [le_abs_self (D k - D q)]
  have hg0 : |D (Pi.single 0 1)| ≤ G := by
    have h1 : |D (Pi.single 0 1)| ≤ ‖D‖ * ‖(Pi.single 0 1 : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one, ← hG] at h1
    exact h1
  have w831488 : 1 ≤ l ^ n := one_le_pow₀ w239942
  have hFn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hF : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have w670555 : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = l ^ n * K' / (n + 1).factorial := ⟨_, rfl⟩
  have w332889 : ∀ m ∈ Set.Icc 1 n, |R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial| ≤ A' := by
    rintro m ⟨hm1, hmn⟩
    have w974735 := (w797648 m (by omega)).trans (add_le_add (w446926 (D := D) hE hδ w308160 hy w227398 w496261 w446436 hm1) le_rfl)
    have hb := w517071 hm1 hmn hδ1 w831488 w736210 w307765 w240611 w582607 w974735 (hRb m hm1) hlo (w521748 0) hg0 w649193
    rw [← hK'] at hb
    rw [hA', show R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial =
      ((n + 1).factorial * R m - (m : ℝ) ^ (n + 1) * h) / (n + 1).factorial by field_simp,
      abs_div, abs_of_pos w670555]
    exact div_le_div_of_nonneg_right hb w670555.le
  have w782524 := (hdiff n R).2 h (k ⬝ᵥ b / (n + 1) - δ) A' M w533920 w332889
  have hR1 := (w797648 (M + 1) le_rfl).trans
    (add_le_add (w446926 (D := D) hE hδ w308160 hy w227398 w496261 w446436 (Nat.le_add_left 1 M)) le_rfl)
  push_cast at hR1 w782524
  rw [pow_succ] at w782524
  have w777486 : l ^ n * D k - l ^ n * (3 * Q * w171972 * δ) ≤ k ⬝ᵥ b := by
    have h1 := w578903 (k := k) (g := fun i => D (Pi.single i 1)) w521748
    rw [← w705692 D k] at h1
    have h2 : 3 * ‖k‖ * (l ^ n * (w171972 * δ)) ≤ l ^ n * (3 * Q * w171972 * δ) := by
      have : ‖k‖ ≤ Q := by linarith only [w227398, norm_nonneg q]
      have h3 : 0 ≤ l ^ n * (w171972 * δ) := by positivity
      have := mul_le_mul_of_nonneg_right this h3
      linarith
    linarith
  exact w403985 hF hFn (Nat.cast_nonneg _) w831488 hδ (by positivity) (by positivity) hA' w782524 hR1 hlo w777486

private theorem w991538 (hdiff : w385263) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) :
    ∃ K : ℝ, ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * fderiv ℝ v x (k - q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ‖fderiv ℝ v x‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖k‖ + ‖q‖ := ⟨_, rfl⟩
  obtain ⟨C1, w821773⟩ : ∃ C1 : ℝ, C1 = (1 + c) * (G + 4) := ⟨_, rfl⟩
  obtain ⟨w171972, w221389⟩ : ∃ w171972 : ℝ, w171972 = 2 + c + C1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (n : ℝ) ^ n * |A| * (G + w171972) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ n * K', fun M hM => ?_⟩
  have w424931 := fun (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) =>
    w177078 hdiff hx hd hom H hG hQ w821773 w221389 hK' hM hδ hδ1
  have w719089 : 0 ≤ (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * w171972) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by rw [w221389, w821773, hQ, hG]; positivity
  generalize (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * w171972) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) = w075764 at w424931 w719089
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have hδ : 0 < min 1 (θ / (w075764 + 1)) := lt_min one_pos (by positivity)
  have w036682 := w424931 _ hδ (min_le_left _ _)
  have w740289 : min 1 (θ / (w075764 + 1)) * w075764 ≤ θ := by
    calc min 1 (θ / (w075764 + 1)) * w075764 ≤ θ / (w075764 + 1) * (w075764 + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) w719089 (by positivity)
      _ = θ := by field_simp
  rw [map_sub]
  linarith

theorem w540913 : w650021 := by
  intro hdiff n c v x k q A _ hx hd hom H
  obtain ⟨K, hK⟩ := w991538 hdiff hx hd hom H
  have := w536055 hK
  simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
  linarith

end w439130.w705092.v262492
