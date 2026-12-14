import P.M50410
import P.M02111

noncomputable section

namespace w439130.w893729.w135607

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

theorem w347702 (w793388 : v342224) (w739702 : v269328) : w699490 fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O]
    (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (N : ℕ → ℕ), v372544 O d B θ → w723047 O d B θ μ →
    (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧ ∀ φ, w799124 d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ (m : Fin (N 32) → ℕ) (G : ∀ w, Fin (N w) → K) (G' : Fin (N 32) → K), μ ≤ ∑ j, m j ∧
      (∀ w ≥ 2, v359387 O d B θ w (G w)) ∧ v359387 O d B θ 32 G' ∧ ∀ i i' l, ∃ y : Fin (N 32) → O,
        (G 7 i * d (G 7 i') - G 7 i' * d (G 7 i)) * G 17 l = ∑ j, (y j : F) • G' j ∧ ∀ j, y j ∈ maximalIdeal O ^ m j := by
  intro F K _ _ _ _ w653367 O d hO hd _ n B θ μ N hA ⟨k, _, ν, M, ev, m, ρ, φ, g, h, h1, h2, h3, h4⟩ he
  have w277002 : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      v359387 O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := v922057 w793388 w739702 F K w653367 O d hO hd n B θ hA w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, w210960.w410123 O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G f w277002 using w277002
  have st : ∀ (w M' : ℕ) (φ' : Fin M' → K) (g' : Fin M' → ∀ i, B i), (∀ j, w799124 d w (φ' j)) →
      (∀ j i, (g' j i : K) = φ' j / θ i ^ w) → (LinearIndependent k fun p j => ev p (g' j)) →
      LinearIndependent k fun p j => ev p (f (w + 2) j) := fun w M' φ' g' r1 r2 w080042 =>
    h.v791119 h3 w080042 fun i l => ((w277002 _ (by omega)).1.v812463 (w277002 _ (by omega)).2 ((h1 i).mul (r1 l)) (by ring) _ fun k => by
      rw [Pi.mul_apply, Subalgebra.coe_mul, h2, r2, div_mul_div_comm, ← pow_add]).imp fun _ h => h.2
  have ind : ∀ e, LinearIndependent k fun p j => ev p (f (2 * e + 2 + 2) j) := fun e => by
    induction e with
    | zero => exact st 2 _ _ _ h1 h2 h3
    | succ e ih => exact st (2 * e + 2 + 2) _ _ _ (w277002 _ (by omega)).1.v675756 (w277002 _ (by omega)).2 ih
  obtain ⟨γ, w674276, w780643⟩ := h.v347674 (g := f 32) (ind 14)
  have hν : ν ≤ N 32 := by simpa using (ind 14).fintype_card_le_finrank
  have c1 := w210960.w180997 O d B θ (w277002 32 (by omega)).1 γ w674276
  refine ⟨fun j => if h : j < ν then m ⟨j, h⟩ else 0, G, _, h4.trans ?_, fun w hw => (w277002 w hw).1, c1, fun i i' l => ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hν))))
    simp
  let δ : Fin (N 7) → ∀ i, B i := fun j k => ⟨_, (hA.1 k).w050415 _ (f 7 j k).2⟩
  have hδ : ∀ j, δ j ∈ v511422 O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f 7 j k).2, rfl⟩
  obtain ⟨w747348, w583709⟩ := w277002 7 (by omega)
  obtain ⟨w462446, w810668⟩ := w277002 17 (by omega)
  obtain ⟨y, w223984, y2⟩ := c1.v812463 (fun j => v082918 (w277002 32 (by omega)).2 (γ j))
    (((w747348.v675756 i).v778588 (w747348.v675756 i')).mul (w462446.v675756 l)) rfl ((f 7 i * δ i' - f 7 i' * δ i) * f 17 l) fun k => by
      have t0 := (hA.1 k).ne
      have u : ∀ j, G 7 j = f 7 j k * θ k ^ 7 := fun j => by rw [w583709, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
      simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, w810668, u, w307282, δ]
      field_simp
      ring
  refine ⟨y, w223984, fun j => ?_⟩
  dsimp only
  split_ifs with hj
  · exact w780643 y j hj (y2 ▸ Ideal.mul_mem_right _ _ (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · simp

section

variable {v : AbsoluteValue w687479 ℝ} (w573381 : IsNonarchimedean v) {ι : Type} [Fintype ι]
include w573381

theorem w422131 (a : ι → w687479) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, v (a i) ≤ t) : v (∑ i, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (w573381 a b).trans (max_le ha hb)) (by simpa) fun i _ => h i

theorem w337850 [DecidableEq ι] (γ : Matrix ι ι w687479) (c : ι → ℝ) (h : ∀ i j, v (γ i j) ≤ c j) : v γ.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply']
  refine w422131 w573381 _ (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ => ?_
  rcases Int.units_eq_one_or σ.sign with e | e <;>
    simpa [e, map_prod] using Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ => h (σ j) j

end

theorem w537158 (w793388 : v342224) (w739702 : v269328) (w544230 : w799452) (w240064 : w749953) :
    w771678 fun {F _ K} _ _ _ _ _ _ _ _ X d => ∀ (l : FinitePlace F) (O : ValuationSubring F)
      [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (q : F) (v : AbsoluteValue w687479 ℝ), O ≠ ⊤ → d ≠ 0 →
      2 ≤ w236986 w687479 K → (∀ a, a ∈ O ↔ l a ≤ 1) → v010040.w652623 v l → q ≠ 0 → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
      v372544 O d B θ → w723047 O d B θ μ → w331452 (w236986 w687479 K) v X (-(μ * Real.log (v (up q)))) := by
  intro F K₀ _ _ _ _ w653367 K _ _ _ _ _ _ _ _ X d hadj hx hD l O _ n B θ μ q v hT hd hg hO w573381 q0 w087246 hq hA hN a U ha
  have hR := w544230 F K₀ w653367 K X d hadj hx hD
  obtain ⟨m, G, G', hm, hG, hG', hw⟩ := w347702 w793388 w739702 F K₀ w653367 O d hT hd n B θ μ _ hA hN fun w hw => (hR w).2.2 hw hg
  have w772319 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (w573381.v815630 a).trans (hO a).symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p1 : v (up (π : F)) ≤ v (up q) := (w573381.v171196 _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
    (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
      (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
  have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    push_cast
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) ((w772319 b).2 b.2)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
  have w942729 : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have int : ∀ w : ℕ, 2 ≤ w → ∀ φ ∈ X.R w 0,
      (∀ V : ValuationSubring K, w070328 V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) →
      ∃ x : Fin _ → w687479, φ = ∑ j, x j • algebraMap K₀ K (G w j) ∧ ∀ j, v (x j) ≤ 1 := fun w hw φ h1 h2 => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact ⟨0, by simp, by simp⟩
    rw [(hR w).1, show {φ | w799124 d w φ} = (Submodule.span F (Set.range (G w)) : Set K₀) from Set.ext (hG w hw).2.1,
      w210960.w899678] at h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1 h1
    refine ⟨x, rfl, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨j, Finset.mem_univ j⟩
    refine (hi j (Finset.mem_univ j)).trans ?_
    rcases eq_or_ne (x i) 0 with e | e
    · simp [e]
    obtain ⟨V, hV, h3⟩ := w240064 F K₀ w653367 K X d hadj hx hD O n B θ hT hA.1 w _ _ (hG w hw) v w772319 (fun j => (x i)⁻¹ * x j) U
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j (Finset.mem_univ j)) (v.nonneg _))
      ⟨i, by rw [inv_mul_cancel₀ e, map_one]⟩
    obtain ⟨c, hc, u, hu, h4⟩ := h2 V hV
    refine (hV _).1 ?_
    convert mul_mem hc (h3 u hu) using 1
    simp only [mul_smul, ← Finset.smul_sum, Function.comp_apply] at h0 h4 ⊢
    rw [← mul_div_assoc, ← h4, Algebra.smul_def, map_inv₀]
    field_simp
  choose y w223984 y2 using hw
  choose x x1 w838305 using fun i => int 7 (by omega) _ (ha i).1.1 (ha i).1.2
  choose x' w862646 w023185 using fun i => int 7 (by omega) _ (ha i).2.1.1 (ha i).2.1.2
  choose z w617143 w020316 using fun i => int 17 (by omega) _ (ha i).2.2.1 (ha i).2.2.2
  refine ⟨fun j => algebraMap K₀ K (G' j), fun i j => ∑ α, ∑ β, ∑ ζ, x i α * x' i β * z i ζ * up (y α β ζ j : F),
    fun j => ⟨?_, fun V hV => ?_⟩, fun i => ?_, ?_⟩
  · exact (hR 32).1.ge (Submodule.subset_span ⟨_, hG'.v675756 j, rfl⟩)
  · obtain ⟨i, hi⟩ := hA.2 (V.comap (algebraMap K₀ K)) fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F w687479 K, hV, w772319]
    obtain ⟨c, hc, u, hθ⟩ := (hA.1 i).log _ hi
    refine ⟨_, mul_mem (hi (w210960.w410123 O d B θ hG' j i)) (pow_mem hc 32), algebraMap K₀ K u, ?_⟩
    simp only [hD, ← map_div₀, ← map_pow, ← map_mul]
    rw [mul_assoc, ← mul_pow, ← hθ, div_mul_cancel₀ _ (pow_ne_zero _ (hA.1 i).ne)]
  · have w501625 := fun α β ζ => congrArg (algebraMap K₀ K) (w223984 α β ζ)
    simp only [map_mul, map_sub, ← hD, map_sum, w942729] at w501625
    simp only [Finset.sum_smul, mul_smul _ (up _)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (dim (w236986 w687479 K) 32)))), ← Finset.smul_sum, ← w501625]
    rw [v778588, x1, w862646, w617143, mul_comm (∑ j, x' i j • _)]
    simp only [map_sum, Derivation.map_smul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    simp only [Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · have w105579 : 0 < v (up q) := v.pos ((map_ne_zero _).2 q0)
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log w105579]
    refine inv_mul_le_one_of_le₀ ((w337850 w573381.1 _ (fun j => v (up q) ^ m j) fun i j => ?_).trans ?_) (by positivity)
    · refine w422131 w573381.1 _ (by positivity) fun α => w422131 w573381.1 _ (by positivity) fun β =>
        w422131 w573381.1 _ (by positivity) fun ζ => ?_
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (mul_le_one₀ (mul_le_one₀ (w838305 i α) (v.nonneg _) (w023185 i β)) (v.nonneg _)
        (w020316 i ζ))).trans (p2 _ _ (y2 α β ζ j))
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one w105579.le ((w573381.v277543 q).2 w087246).le hm

end w439130.w893729.w135607
