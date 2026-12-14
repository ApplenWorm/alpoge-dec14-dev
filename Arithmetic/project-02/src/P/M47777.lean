import P.M83343
import P.M70738
import P.M02111

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem w713099 : w949151 → v556251 → w799452 → w749953 → w884780 := by
  intro w703352 w496660 w544230 w284257 F K₀ _ _ _ _ w653367 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O _ n B θ ch s w419318 hd hg hO w890316 hA
  obtain ⟨ν, m, w929335, hν, hm, hs, w075897, w307406, w734129⟩ := w703352 F K₀ w653367 O d w419318 hd n B θ ch s _ hA
    fun w hw => (w544230 F K₀ w653367 K X d hadj hx hD w).2.2 hw hg
  have deep : ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → ∀ (q : F) (v : AbsoluteValue w687479 ℝ), v010040.w652623 v l → l q < 1 →
      (∀ a, l a < 1 → l a ≤ l q) → w262278 v X n₀ n₁ (fun w j => algebraMap K₀ K (w929335 w j)) (up q) ν m := by
    intro n₀ n₁ h₀ h₁ h₂ q v w573381 _ hq
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have w802905 : ∀ a : O, v (up (a : F)) ≤ 1 := fun a => (w573381.v815630 _).2 ((hO _).1 a.2)
    have p1 : v (up (π : F)) ≤ v (up q) := (w573381.v171196 _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
      (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
    have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      push_cast
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (by positivity) (w802905 b)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
    have w942729 : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨fun i i' k => ?_, fun i k => ?_⟩
    · obtain ⟨y, w223984, y2⟩ := (w734129 n₀ n₁ h₀ h₁ h₂).1 i i' k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [hD, ← map_mul, ← map_sub, w223984, map_sum, w942729]
      · dsimp only
        split_ifs with h
        exacts [p2 _ _ (y2 j h), w802905 _]
    · obtain ⟨y, w223984, y2⟩ := (w734129 n₀ n₁ h₀ h₁ h₂).2 i k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [← map_mul, w223984, map_sum, w942729]
      · dsimp only
        split_ifs with h
        exacts [by simpa using p2 1 _ (by simpa only [pow_one] using y2 j h.1 h.2), w802905 _]
  choose w268332 w236722 using fun i => w496660 F K₀ w653367 O d w419318 hd (B i) (θ i) (hA.1 i)
  refine ⟨ν, m, hν, hm, hs, fun w j => algebraMap K₀ K (w929335 w j), ?_, deep⟩
  refine ⟨(Finset.univ.biUnion w268332).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (w890316 _).2 ⟨_, rfl⟩⟩
    rw [(w544230 F K₀ w653367 K X d hadj hx hD w).1]
    have w181343 : {φ | w799124 d w φ} = (Submodule.span F (Set.range (w929335 w)) : Set K₀) := by
      ext φ; exact (w075897 w hw).2.1 φ
    rw [w181343, w210960.w899678]; rfl
  intro v w573381
  have w772319 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (w573381 a).trans (hO a).symm
  refine ⟨fun w hw a U w350689 w158765 => w284257 F K₀ w653367 K X d hadj hx hD O n B θ w419318 hA.1 w _ (w929335 w)
    (w075897 w hw) v w772319 a U w350689 w158765, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with w591657
  have w413239 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have w737560 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F w687479 K, hV]; exact w772319 a
  have w214008 : w652623 O W := by
    intro a; rw [w413239, ← IsScalarTower.algebraMap_apply]; exact w737560 a
  set i := ch W with hi
  have w739831 : (B i : Set K₀) ⊆ W := hA.2.1 W w214008
  have P := hA.1 i
  obtain ⟨c, w673740, u, hθ⟩ := P.log W w739831
  have w636478 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have w592488 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have w148780 : ∀ w, 2 ≤ w → ∀ j, w929335 w j / θ i ^ w ∈ B i := fun w hw j =>
    w210960.w410123 O d B θ (w075897 w hw) j i
  have w428092 : ∀ w j, algebraMap K₀ K (w929335 w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (w929335 w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), w592488,
    ⟨algebraMap K₀ K c, (w413239 c).1 w673740, algebraMap K₀ K u, by rw [pow_one]; exact w636478⟩, ?_, ?_⟩
  · intro w hw j
    rw [w428092]; exact (w413239 _).1 (w739831 (w148780 w hw j))
  intro hT
  have w970608 : W ∉ w268332 i := by
    intro w603770
    apply hT
    have w181343 : {φ ∈ V | C.v542217 F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, w890316]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (w413239 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(w413239 f).1 hf, f, rfl⟩
    rw [w181343]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, w603770⟩, rfl⟩
  have w005232 := w236722 i W w970608 w214008 w739831
  have w752278 : ∀ b ∈ B i, ∃ a : w687479, algebraMap K₀ K b - algebraMap w687479 K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, w527694, hpb⟩ := w005232 b hb
    refine w210960.w230297 O V (fun a => (w737560 a).2 a.2) _ ((w413239 b).1 (w739831 hb)) p w527694 ?_
    rw [w591657, w210960.w432597] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := w752278 _ (w148780 w hw j)
    exact ⟨a, by rw [w428092]; exact ha⟩
  have w293279 : algebraMap K₀ K (w929335 2 j) =
      algebraMap K₀ K (w929335 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← w428092, div_mul_cancel₀ _ (pow_ne_zero _ w592488)]
  have hq : algebraMap K₀ K (w929335 2 j / θ i ^ 2) ∈ V := (w413239 _).1 (w739831 (w148780 2 le_rfl j))
  by_cases w523213 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have w307406 : w929335 2 j / θ i ^ 2 ∈ W.nonunits := w307406 j hj W w214008 w523213
    rw [w591657, w210960.w432597] at w307406
    have h2 := w210960.w072068 V (V.pow_mem ((w413239 c).1 w673740) 2) w307406
    refine ⟨algebraMap K₀ K (w929335 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [w293279, w636478]; ring
  ·
    push Not at w523213
    obtain ⟨b, hb, w872332⟩ := w523213
    obtain ⟨a, ha⟩ := w752278 b hb
    set u' := algebraMap K₀ K b - algebraMap w687479 K a with hu'
    have w575570 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [w591657, w210960.w432597] at w872332
    obtain ⟨hs0, w585401⟩ := w210960.w810151 V w872332
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, w575570]
    have w327823 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply w327823; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact w210960.w072068 V w585401 ha
    have w425588 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := w210960.w072068 V hq hc'
    have h2 := w210960.w072068 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (w929335 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (w929335 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (w929335 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [w293279, w425588]; ring

end w439130.w893729.Scheme
