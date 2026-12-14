import P.M32831
import P.M41451
import P.M18732
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem v356603 (l1 : v804937) (w166225 : w810138.w556393) (w924829 : w311857) (w568345 : w939296) (w180261 : w438664) (w412565 : w080348) (w497427 : w973823) : w744651 := by
  intro g 𝔫
  by_cases h : ∃ τ, w810138.w496948 𝔫 τ
  swap
  · exact ⟨0, 𝔫.zero_mem, fun τ hτ => absurd ⟨τ, hτ⟩ h⟩
  obtain ⟨τ₀, h⟩ := h
  obtain ⟨N, hN, h1⟩ := (w924829 g 𝔫 τ₀ h).2.2.1
  obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
  refine ⟨_, h2, fun τ hτ => ?_⟩
  obtain ⟨τ', h4, h5⟩ := w810138.w645496.T.v379739 l1 w166225 w924829 w568345 w180261 w412565 w497427 g 𝔫 τ N t hτ hN h2 h3
  exact ⟨τ', h4, h5.2 _ h2 rfl, h5.2⟩

theorem w863697 : w378386 1 (J (Fin g) ℚ) := ⟨_, w713230, w794504 ℚ⟩
theorem w477193 {X Y : ℕ} {x y : w772616 g r ℚ} (h : w378386 X x) (h' : w378386 Y y) :
    w378386 (2 * (Fintype.card (w613553 g) ^ 2 * (X * Y))) (w601501 x y) :=
  (((h'.v159054.mul w863697).mul h).v121055 ((h.v159054.mul w863697).mul h')).mono (le_of_eq (by ring))
theorem w600295 {X k : ℕ} {a : v460876 g ℚ} {v : w772616 g r ℚ} {S : w599178 r ℚ} (hk : k ≤ X) (ha : w378386 X a) (w573381 : w378386 X v)
    (hS : w378386 X S) : w378386 (X + Fintype.card (w613553 g) * (X * 1)) (v602622 (k : ℚ) a v S) := w534772.2 fun i j => by
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective j
  have le := Nat.le_add_right X (Fintype.card (w613553 g) * (X * 1))
  have h1 : w378386 _ ((k : ℚ) • (1 : w599178 r ℚ)) := (w855779.smul k).mono (((mul_one k).trans_le hk).trans le)
  have h0 : ∃ z : ℤ, |z| ≤ (X + Fintype.card (w613553 g) * (X * 1) : ℕ) ∧ (z : ℚ) = 0 := ⟨0, Nat.cast_nonneg _, rfl⟩
  rw [v602622, w001122, neg_smul]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [w534772.1 (ha.mono le) x y, h0, w534772.1 (w573381.mono le) x y,
    w534772.1 ((w573381.v159054.mul w863697).v480196.mono (Nat.le_add_left _ _)) x y, w534772.1 h1.v480196 x y, w534772.1 (hS.mono le) x y,
    h0, h0, w534772.1 h1 x y]

theorem w579063 (m1 : w819929) (w066881 : w867821) (g r : ℕ) : ∃ f, Poly f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : w772616 g r ℚ)
    (W : w599178 r ℚ), w279396 𝔥 B L → 0 < q → q ≤ X → w378386 X V → w378386 X W → W.IsSymm →
      w773707 (v453658 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → w591806 𝔥.toSubmodule X → w591806 B X → w591806 L X →
      w591806 𝔨.toSubmodule (f X) := by
  have n0 := Poly.const (Fintype.card (w613553 g))
  have w399631 := Poly.v011996.mul .v011996
  have w514551 := (Poly.const 2).mul .v011996
  have w532452 := fun {f} (h : Poly f) => (Poly.const 2).mul ((n0.pow 2).mul (Poly.v011996.mul h))
  have P := (((((w514551.mul .v011996).mul .v011996).add (w514551.mul (n0.mul w399631))).add (w514551.mul (w532452 .v011996))).add (w532452 (n0.mul w399631))).add
    (w514551.mul w514551)
  refine ⟨_, P.add (n0.mul (P.mul (.const 1))), fun ε 𝔥 B L 𝔨 q X V W t q0 w087246 hV hW hs w391106 s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := w315547 (w679962 w066881 (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have w105579 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have w778853 : 1 ≤ X := q0.trans_le w087246
  beta_reduce
  generalize w512847 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | w378386 (Z + Fintype.card (w613553 g) * (Z * 1)) A}
  let Φ := w659328 (v453658 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ w906864 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, w378386 X a → w378386 X v → w378386 X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v w573381 S hS ia w136914 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((w391106 _).1 ((hm _).2 ⟨k, hε, a, ha, v, w573381, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = v602622 ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • w601501 V v - w601501 V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (w580742 w066881 (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [w651891 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, w968964, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have w747348 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have w583709 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have w462446 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have w810668 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have w623347 : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) w810668
    have w912599 := w378386.mul (m := w613553 g) ia hV
    rw [e]
    exact w600295 (by omega) ((ia.smul _).mono (by omega))
      (((((w136914.smul _).mono w747348).v121055 ((w912599.smul _).mono (w462446 _))).add ((hV.smul _).mono w623347)).mono (by omega))
      ((((((is.smul _).mono w747348).add (((w477193 hV w136914).smul _).mono (w462446 _))).v121055 (w477193 hV w912599)).add
        ((hW.smul _).mono w810668)).mono (by omega))
  rw [← w938256 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, w573381, S, hS, e⟩ := (hm _).1 ((w391106 _).2 hA)
  have w450000 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem w416803 w416803 w416803)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => w450000 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ w416803 w416803) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => w450000 0 𝔥.zero_mem _ h2 0 L.zero_mem w416803 ⟨Z, h1, rfl⟩ w416803) v w573381)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => w450000 0 𝔥.zero_mem 0 B.zero_mem _ h2 w416803 w416803 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this

theorem w891188 (w079641 : v972529) (w258653 : w781981) (w399601 : w573018) {α : v460876 (g + r) ℚ} (h : v879467 α) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    w913766 α (w913766 α⁻¹ T) = T := by
  rw [← ((w258653 g r T hT).2.2.2 _ (w399601 g r α h).1).2.2 α h, mul_nonsing_inv _ (w315547 h), ((w079641 _).2.2.1 T).1]
theorem w342153 (m1 : w819929) {𝔥 : Lie g} {B : Submodule ℚ (w772616 g r ℚ)} {L : Sub r} (t : w279396 𝔥 B L) (ε : Bool) :
    v599993 g r ∈ (mk ε 𝔥 B L).normalizer := (LieSubalgebra.mem_normalizer_iff' _ _).2 fun A hA => by
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  obtain ⟨c, -, a, ha, v, w573381, S, hS, rfl⟩ := (hm _).1 hA
  rw [v599993, w474558 _ _ _ _ _ _ m1 (t.1 a ha) w770359]
  refine (hm _).2 ⟨0, fun _ => rfl, 0, 𝔥.zero_mem, v, w573381, _, L.smul_mem 2 hS, ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, w580215, one_smul, mul_one]

theorem w489005 (w079641 : v972529) (m1 : w819929) (w066881 : w867821) (w258653 : w781981) (w399601 : w573018) (w605206 : w537219) (ms : w414082) (g r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f, Poly f ∧ ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w117227 𝔩 N → w496948 𝔩 T → (w668408 𝔩 T → w591806 𝔩.toSubmodule (f N)) ∧
      ∃ w431854 : Lie (g + r), w591806 w431854.toSubmodule (f N) ∧ w431854 ≤ 𝔩 ∧ w496948 w431854 T ∧ v460018 w431854 T = v460018 𝔩 T ∧
        ∀ 𝔲, v482476 g 𝔲 ≤ 𝔩 → v482476 g 𝔲 ≤ w431854 := by
  obtain ⟨e, he⟩ := ms g r c hc
  obtain ⟨f, pf, hf⟩ := w579063 m1 w066881 g r
  refine ⟨_, pf.comp ⟨e, fun _ => le_rfl⟩, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, w087246, hs, w573381, hs', w391106, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have w837989 := w679962 w066881 (one_mem _) ((q : ℚ)⁻¹ • w973183 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := w315547 w837989
  obtain ⟨pq', w550517, -, w911673⟩ := w399601 g r _ w837989
  have n1 := (((w399601 g r _ pq').2.2.2 _ _ (w066414 hu w391106)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := w605206 g r _ n1.1
  obtain ⟨t1, t2, w823203, w748634⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨w570428, w247127, -⟩ := w748634 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 w087246 ⟨v, by exact_mod_cast w573381, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨w431854, c2⟩ := w922011 hu (mk false (v918797 𝔨) (v527400 𝔨) (v638756 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have w187560 := ((a3 _ w570428.2.1 (w342153 m1 t1 false)).2.2.2 w570428).2.1
  rw [e0, e1, e2, ← w247127] at w187560
  have w747348 := (w911673 _ _ c2).2.2 _ n1.1
  have w583709 := ((w911673 _ _ w391106).2.2 _ n1.1).2.2.1
  rw [w891188 w079641 w258653 w399601 w837989 hT.1] at w747348 w583709
  refine ⟨fun h => key true 𝔩 (w823203 (hA h) ▸ w391106 :), w431854, key false w431854 c2, (w907795 hu c2 w391106).1 t2, w747348.1 w570428,
    by rw [← w747348.2.2.1, w187560, w583709], fun 𝔲 h => (w907795 hu (w550517 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (w746400 m1).2 ((w907795 hu (w550517 𝔲) w391106).2 h hA), rfl⟩

theorem w245487 (w079641 : v972529) (m1 : w819929) (w066881 : w867821) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (ms : w414082) : w209466 := by
  intro g r c hc
  obtain ⟨f, pf, hf⟩ := w489005 w079641 m1 w066881 w258653 w399601 w605206 ms g r hc
  obtain ⟨e, he⟩ := (w947696 (w613553 (g + r) × w613553 (g + r))).comp pf
  refine ⟨e, fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := v757872 ((hf 𝔥 T N hT hS (((w743280 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (w091031 (w613553 (g + r) × w613553 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : v460876 (g + r) ℤ, toC (v886128 B) = w973183 ℂ B := w801420 ℂ
  have w456038 : Submodule.span ℂ (Set.range fun k => w973183 ℂ (h k)) ≤ v015092 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have w475049 : ∀ Y, (∀ k, w406599 ℂ (w973183 ℂ (l k)) ⬝ᵥ w406599 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => w973183 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => w475049 Y ((h4 ℂ Y).1 hY)) w456038, fun Y => ⟨fun hY k => (w305027 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => w456038 (w475049 Y fun k => (w305027 _ _).trans (hY k))⟩⟩

theorem w141881 (G X : ℕ) : {𝔨 : Lie G | w591806 𝔨.toSubmodule X}.Finite := by
  have h1 : {A : v460876 G ℚ | w378386 X A}.Finite := Set.Finite.image (w973183 ℚ) (s := {B : v460876 G ℤ | ∀ i j, |B i j| ≤ X})
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-X : ℤ) X).subset fun B h i j => abs_le.1 (h i j))
  refine Set.Finite.of_finite_image (f := fun 𝔨 => {A ∈ 𝔨.toSubmodule | w378386 X A})
    (h1.finite_subsets.subset (Set.image_subset_iff.2 fun _ _ _ h => h.2)) fun 𝔨 h w395336 h' e => ?_
  exact LieSubalgebra.toSubmodule_injective (le_antisymm (le_trans h (Submodule.span_le.2 fun A hA => (e.le hA).1))
    (le_trans h' (Submodule.span_le.2 fun A hA => (e.ge hA).1)))

theorem w305471 (w079641 : v972529) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (γ : w467740 g) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    ∃ δ : w467740 (g + r), w419489 δ ∧ ∀ᶠ T' in 𝓝[w982834 g r] T, ∀ c, v354052 c (v089970 γ.1 (v918804 T')) → w869835 c (v089970 δ.1 T') := by
  obtain ⟨a1, a2, -, w321856, cs, -⟩ := w894543 g r
  obtain ⟨b, hb⟩ : ∃ b : w772616 g r ℤ, ∀ i j, |(toR (v886128 γ.1) * w340883 T + w343542 (w973183 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (v886128 γ.1) * w340883 T) i j), fun i j => by
      simpa [w343542, sub_eq_add_neg] using abs_sub_round ((toR (v886128 γ.1) * w340883 T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (w066881 g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((w573579 (w343542 (w973183 ℚ b)) (toR (v886128 γ.1) * w340883 T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((w079641 g).2.1 γ).1
  have w419095 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((w066881 g r).1 ℚ).1 _).1 ((w066881 g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (w001122 ..).symm.trans
      ((congrFun (congrFun (congrArg (w835325 ℚ) e') i) j).trans (w001122 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (w001122 ..).symm.trans
      ((congrFun (congrFun (congrArg (w785456 ℚ) e') i) j).trans (w001122 ..))
    exact sub_left_injective h2 ▸ h1
  have ev : ∀ {m n : Type} [Finite m] [Finite n] (F : w772616 g r ℝ × w300491 r → Matrix m n ℝ), Continuous F →
      (∀ i j, |F (w340883 T, w833695 T) i j| ≤ 1 / 2) → ∀ᶠ T' in 𝓝[w982834 g r] T, ∀ i j, |F (w340883 T', w833695 T') i j| ≤ 1 :=
    fun F hF h => eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hF.matrix_elem i j).abs.tendsto _).comp ((w321856 T hT).prodMk (cs T hT))).eventually_le_const
        ((h i j).trans_lt (by norm_num))
  have c1 : Continuous fun p : w772616 g r ℝ × w300491 r => toR (v886128 γ.1) * p.1 := continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : w772616 g r ℝ × w300491 r => w601501 (w343542 (w973183 ℚ b)) (toR (v886128 γ.1) * p.1) :=
    ((c1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub (continuous_const.matrix_mul c1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev (fun p => toR (v886128 γ.1) * p.1 + w343542 (w973183 ℚ b)) (c1.add continuous_const) hb,
    ev (fun p => p.2.map re + (2 : ℝ)⁻¹ • w601501 (w343542 (w973183 ℚ b)) (toR (v886128 γ.1) * p.1) + w343542 s)
      (((continuous_snd.matrix_map continuous_re).add (c2.const_smul (2 : ℝ)⁻¹)).add continuous_const) hs]
    with T' h1 h2 h3 c hc
  have h4 := (a2 (v918804 T') h1.2 (w340883 T') (w833695 T') (a1 T' h1).2.1).2.2.2.2 _ hγ (w973183 ℚ b) s w419095
  rw [show v749107 _ _ _ = T' from (a1 T' h1).1, ← e, ← (w079641 _).1, ← (w079641 _).1] at h4
  obtain ⟨w456038, w475049, w303567, w824431, -⟩ := a2 _ hc.1 (toR (v886128 γ.1) * w340883 T' + w343542 (w973183 ℚ b)) _ ((a1 T' h1).2.1.add (((w419095.map Rat.cast).add
    ((w573579 (w343542 (w973183 ℚ b)) (toR (v886128 γ.1) * w340883 T') m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨w456038, w475049.symm ▸ hc, w303567.symm ▸ h2, fun i j => le_of_eq_of_le (congrArg abs ?_) (h3 i j)⟩
  exact (congrArg re (congrFun (congrFun w824431 i) j)).trans
    ((add_assoc (w833695 T' i j).re (w343542 s i j) _).symm.trans (add_right_comm _ _ _))

theorem w187845 (w079641 : v972529) (w550863 : w526792) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (w475316 : w149117)
    (ms : w414082) : w572068 := by
  intro g r
  have w831843 : ∀ {𝔥 : Lie (g + r)} {T}, w668408 𝔥 T → w496948 𝔥 T ∧ v460018 𝔥 T = w224530 𝔥 := fun h => ((w743280 g r).2.2 _ h.1).2.2.1 _ h
  have h1 : ∀ 𝔩 : Lie (g + r), ∃ N, w117227 𝔩 N := fun 𝔩 => (w498145 𝔩.toSubmodule).imp fun N h => ⟨1, fun _ => one_mulVec _, by
    have : v886128 (1 : w467740 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    simp only [inv_one, this, Matrix.one_mul, Matrix.mul_one]
    exact h⟩
  refine ⟨h1, fun c N hc => ?_, fun Γ 𝔥 T hΓ hA T' hT' hc => ?_⟩
  · obtain ⟨f, -, hf⟩ := w489005 w079641 m1 w066881 w258653 w399601 w605206 ms g r hc
    exact ⟨_, w141881 _ (f N), fun 𝔩 T hT hS => ⟨fun h => (hf 𝔩 T N hT hS (w831843 h).1).1 h, fun h => (hf 𝔩 T N hT hS h).2⟩⟩
  obtain ⟨N, hN⟩ := h1 𝔥
  obtain ⟨O, K, w802905, w538570, w179563, w413218, w225275⟩ := (w550863 g).2.2.2.2 (v918804 T') hT'.2
  obtain ⟨c, G, c0, hG⟩ := (w550863 g).2.2.2.1 K w413218 w179563
  obtain ⟨f, -, hf⟩ := w489005 w079641 m1 w066881 w258653 w399601 w605206 ms g r c0
  choose δ hδ w472162 using fun γ => w305471 w079641 m1 w066881 w894543 γ hT'
  have tr : ∀ γ : w467740 (g + r), w419489 γ → ∀ 𝔩, ∃ 𝔪, w773707 (v886128 γ.1) 𝔩 𝔪 ∧ (w117227 𝔩 N → w117227 𝔪 N) ∧ ∀ T ∈ w982834 g r,
      (w668408 𝔩 T → w668408 𝔪 (v089970 γ.1 T)) ∧ v089970 γ.1 '' v460018 𝔩 T = v460018 𝔪 (v089970 γ.1 T) := fun γ h 𝔩 => by
    have w837989 := ((w066881 g r).2.2.1 γ h).1
    obtain ⟨𝔪, c⟩ := w922011 (w315547 w837989) 𝔩
    obtain ⟨w747348, -, w583709⟩ := (w399601 g r _ w837989).2.2.2 _ _ c
    rw [← funext ((w079641 _).1 γ.1)] at w583709
    exact ⟨𝔪, c, w747348 γ rfl N, fun T hT => ⟨(w583709 T hT).2.1, (w583709 T hT).2.2.1⟩⟩
  have fin : (⋃ γ ∈ (G : Set (w467740 g)), ⋃ 𝔫 ∈ {𝔨 : Lie (g + r) | w591806 𝔨.toSubmodule (f N)},
      {𝔨 | w773707 (v886128 (δ γ).1) 𝔨 𝔫}).Finite := G.finite_toSet.biUnion fun γ _ => (w141881 _ _).biUnion fun 𝔫 _ =>
    Set.Subsingleton.finite fun 𝔨 h w395336 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm
  have w861866 := fin.inter_of_left {𝔨 | ∃ T₁, w668408 𝔨 T₁ ∧ v460018 𝔨 T₁ ⊆ w059429 Γ (v460018 𝔥 T)}
  have ev := eventually_nhdsWithin_iff.1 ((G.eventually_all.2 fun γ _ => w472162 γ).and (mem_nhdsWithin_of_mem_nhds
    ((w802905.preimage (f := v918804) (continuous_id.matrix_submatrix _ _)).mem_nhds w538570)))
  have key := mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hc).and_eventually ev).mono
    (q := fun X => X ∈ ⋃ 𝔨 ∈ _, w224530 𝔨) (by
      rintro _ ⟨⟨γ, hγ, T₁, hT₁, rfl⟩, h⟩
      obtain ⟨𝔨, -, w456038, w475049⟩ := tr γ (hΓ γ hγ) 𝔥
      have w303567 := (w475049 T₁ hT₁.1).1 ⟨hT₁.1, hA.2.1, sub_add_cancel (w779923 T₁) (w779923 T) ▸ (v015092 𝔥).add_mem hT₁.2 hA.2.2⟩
      obtain ⟨h2, h3⟩ := h w303567.1
      obtain ⟨γ₀, g1, g2⟩ := hG _ (w225275 ⟨h3, w303567.1.2⟩)
      obtain ⟨𝔫, n1, w570428, w074350⟩ := tr _ (hδ γ₀) 𝔨
      have w809400 := (w074350 _ w303567.1).1 w303567
      refine Set.mem_biUnion (s := _ ∩ {𝔨 | ∃ T₁, w668408 𝔨 T₁ ∧ v460018 𝔨 T₁ ⊆ w059429 Γ (v460018 𝔥 T)}) ⟨Set.mem_biUnion g1
        (Set.mem_biUnion (s := {𝔨 : Lie (g + r) | w591806 𝔨.toSubmodule (f N)})
          (t := fun 𝔫 => {𝔨 | w773707 (v886128 (δ γ₀).1) 𝔨 𝔫}) ((hf 𝔫 _ N (h2 γ₀ g1 c g2) (w570428 (w456038 hN)) (w831843 w809400).1).1 w809400) n1),
        _, (w475049 T hA.1).1 hA, ?_⟩ ((w831843 w303567).2 ▸ (w475316 g r 𝔨 _ (w831843 w303567).1).1)
      rw [← (w475049 T hA.1).2]
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨γ, hγ, X, hX, rfl⟩))
  rw [w861866.closure_biUnion, Set.mem_iUnion₂] at key
  obtain ⟨𝔨, ⟨-, T₁, w456038, w475049⟩, w303567⟩ := key
  exact w475049 ((w475316 g r 𝔨 T₁ (w831843 w456038).1).2.2.1 T' hT' ((w831843 w456038).2.symm ▸ w303567))

end w228282.w556393
