import P.M19929
import P.M10278
import P.M49751
import P.M60207
import P.M92028

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem w539297 {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : w299695.w524132 R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ w299695.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), w654877 c Q χ → 0 < ν → (w163463 A)ᵀ * Q = ε • (Q * w163463 A) →
    ε * (w163463 A * w163463 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, w747348, H⟩ := w394268 κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := w389975 κ c hc R₀ hR hκ hcR
  refine ⟨C, w747348, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem w597324 (w624511 : w831177) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : w299695.w524132 R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ w299695.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), w654877 c Q χ → w654877 c Q' χ' → 0 < ν → Q * w163463 B' = (Q' * w163463 B)ᵀ →
    2 * (w163463 B' * w163463 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, w747348, H⟩ := w539297 (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, w747348, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : w163463 (fromBlocks 0 B' B 0) = fromBlocks 0 (w163463 B') (w163463 B) 0 := by
    simp [w163463, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((w624511 κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (w163463 B), two_mul] using h2

end

theorem w062487 (w624511 : w831177) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : w299695.w524132 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ w299695.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : w300491 g,
    v354052 c τ → ∃ χ, w654877 c' (w814766 τ ⊗ₖ (w814766 τ)⁻¹) χ := by
  obtain ⟨a, w747348, ha, H⟩ := w614009 g c hc R₀ hR hκ hcR
  obtain ⟨b, w583709, hb, H'⟩ := w389975 (w613553 g) a ha _ (hR.E 2) (w299695.up (w299695.w079476 hR hκ)) w747348
  rw [w299695.w579519] at w583709
  have := lt_min ha hb
  exact ⟨_, w299695.w117147 (k := 3) hR (by have := w299695.w626886 (w299695.w956890 (k := 3) w747348) (w299695.w956890 w583709); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    pow_pos this 2, fun τ h => ⟨_, ((w624511 _ _ _ _ _ this ((w624511 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((w624511 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem w264246 (h1 : v804937) (h2 : v972529) (h5 : w311857) (w624511 : w831177) : w790942 := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', w747348, hc', w⟩ := w062487 (g := g) w624511 hc hR hκ hcR
  obtain ⟨C, w583709, H⟩ := w597324 (κ := w613553 g × w613553 g) w624511 hc' (hR.E 4) (w299695.up (w299695.w053744 hR hκ)) w747348
  rw [w299695.w579519] at w583709
  refine ⟨C * (2 * (Fintype.card (w613553 g × w613553 g) + 1)), w299695.w839805 (k := 11) hR (w299695.w956890 w583709) (by positivity) (by have := w299695.up (k := 11) (w299695.w302924 hR hκ); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear w747348 w583709 hcR hκ hR
  obtain ⟨χ, w247127⟩ := w τ r
  obtain ⟨χ', w187560⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨w087246, w105579, w358612, -⟩ : (∀ Y, v987712 (w163463 v) Y ∈ w398963 𝔷) ∧ (∀ Y ∈ w398963 𝔷, v987712 (w163463 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (v987712 (w163463 v) Y * Z).trace = (Y * v987712 (w163463 v) Z).trace) ∧ _ := q D v p
  have w109557 : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have w595371 : ∀ P Q : v460876 g ℤ, w163463 (P ⊗ₖ Qᵀ) = w163463 P ⊗ₖ (w163463 Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have w674330 := w009280 γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (w613553 g × w613553 g) + 1) * D ^ 2) w247127 w187560 (by positivity) (w006849 fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← w609482 (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), w889865, w018545, transpose_transpose, ← mul_assoc C] at this
  · simp only [w798397, w595371, w889865, w018545, transpose_transpose]
    rw [v179057 h1 r.1 (w778110 hz.2.1 (w087246 _)), v179057 h1 r'.1 (w745746 γ (w778110 hz.2.1 (w087246 _))), w982188 h2 γ hw.1]
    have k : ∀ W ∈ w398963 𝔷, (w040329 τ' - w040329 τ) * W = W * (w040329 τ' - w040329 τ) := fun W hW => w618419 (fun B hB =>
      (w618419 (fun A hA => by rw [← w229953, ← w229953, hc A hA B hB]) hw.2).symm) hW
    have w456038 : ∀ W ∈ w398963 𝔷, w040329 τ' * W * w040329 τ' = w040329 τ * W * w040329 τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - w040329 τ' * k W hW +
        k W hW * w040329 τ' - k _ (w365572 hz hW)
    have w475049 : ∀ Y Z, D * (w040329 τ * v987712 (w163463 v) Y * w040329 τ * Z).trace =
        (w040329 τ * v987712 (w163463 v) Y * (w040329 τ * v987712 (w163463 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← w358612, w105579 _ (q0 _ (w087246 Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ w109557.ne' ?_
    rw [w475049, trace_mul_comm, ← w475049, ← w456038 _ (w087246 Y), ← mul_assoc _ _ (w163463 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * w163463 γ⁻¹.1 * w163463 γ.1 = x from fun x => by
      rw [mul_assoc, w674330, mul_one]]
  · have e : w163463 v * w163463 v = (D : ℝ) • w163463 v := Matrix.ext fun p q => by
      rw [← w609482 (w163463 v * w163463 v), w889865, w105579 _ (w087246 _), Matrix.smul_apply, w609482, Matrix.smul_apply]
    have := v252668 (P := (D : ℝ)⁻¹ • w163463 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ w109557.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ w109557] at this
    rw [w798397, w798397, w595371, w595371, mul_assoc (w163463 v), ← mul_assoc _ _ (w163463 v), ← mul_kronecker_mul,
      ← transpose_mul, w674330, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this w109557.le]

theorem w208702 (h1 : v804937) (h3 : w556393) (h4 : w129794) (d1 : w514288) (w020316 : w230523.w849656) (w393090 : w434455) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : w299695.w524132 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ w299695.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → v354052 c τ → w496948 𝔫 τ → v699124 (v512875 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), w496948 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, w238469 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ w398963 𝔷) ∧ v699124 (v512875 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, w704652, H⟩ := w393090 g c hc R₀ hR hκ hcR
  obtain ⟨b, w113818, Z⟩ := w020316 (w613553 g) _ (hR.E 1) (w299695.w079476 hR hκ)
  rw [w299695.w579519] at w113818
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, w624511, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, w299695.v791119 (k := 13) hR (by have := w299695.up (k := 13) w113818; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear w704652 w113818 hcR hκ hR
  obtain ⟨𝔷, w617143, w209388⟩ := w624511 (v512875 𝔫)
  have n' : w496948 (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (w442435 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (w990276 hA.1), (w209388 _).2 fun B hB => by
      have k := (w209388 _).1 (w990276 hA.2)
      linear_combination (norm := noncomm_ring) w040329 τ * k B hB - k B hB * w040329 τ -
        w618419 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, w747348, w583709⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * v886128 _ + v886128 _ * A = 0
      rw [← zero_sub, w660840, w851439, show v886128 (0 : v460876 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, w238469]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (w617143 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have w838305 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((w617143 B).1 hB.2 A hA).symm, fun Y w223984 y2 => (w442435 h4 _ _).ge
    ⟨(s2 Y).2 w223984, (w209388 Y).2 y2⟩, w747348, w583709.trans (up w838305 (by positivity) (up w838305 (by positivity)
      (up w838305 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem w212225 (h1 : v804937) (h2 : v972529) (h3 : w556393) (h4 : w129794) (h5 : w311857) (w004267 : w973823) (w754179 : w814132) (h12 : w997614)
    (w222901 : w299695.w568835) (d1 : w514288) (w020316 : w230523.w849656) (w393090 : w434455) (ta : w790942) (tb : w617873) : w753392 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, w564077, Ha⟩ := w208702 (g := g) h1 h3 h4 d1 w020316 w393090 hc hR hκ hcR
  obtain ⟨C1, w704652, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨w171972, w113818, H2⟩ : ∃ C : ℝ, C ≤ w299695.E 12 R₀ ∧ w299695.w509102 g c C := ⟨_, le_rfl, w222901 g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', w553221, hc', w⟩ := w614009 g c hc R₀ hR hκ hcR
  obtain ⟨w534748, w995117, w478572⟩ := w394268 (w613553 g) c' hc' _ (hR.E 2) (w299695.up (w299695.w079476 hR hκ)) w553221
  rw [w299695.w579519] at w995117
  obtain ⟨k, w452664, hk⟩ : ∃ k : ℕ, k ≤ w299695.E 12 R₀ ∧ max (max C1 w171972) (max w534748 1) < 2 ^ k := ⟨_, le_rfl,
    w299695.w651855 (max_le (max_le w704652 w113818) (max_le (w299695.w956890 w995117) (inv_one.symm.trans_le (hR.E 12).v959750)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((w613553 g × w613553 g) × w613553 g × w613553 g ⊕ (w613553 g × w613553 g) × w613553 g × w613553 g ⊕ w613553 g × w613553 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, w299695.v791119 (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := w299695.up (k := 14) w452664; have := w299695.w718892 14 hκ; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), fun τ X Y r => ?_⟩
  clear w564077 w704652 w113818 w553221 w995117 w452664 hcR hκ hR
  obtain ⟨S, S1, w649985⟩ := v655071 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : w300491 g) =>
    ∃ 𝔩, w496948 𝔩 p ∧ v547096 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      w290982 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • w040329 p - v987712 (w163463 (of fun i j => d (some (.inl (i, j))))) (w040329 τ) ∈ w398963 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, w042049, w182631, w682313⟩ ⟨w431854, w087246, w105579, w358612, -, w343697⟩
    obtain rfl := le_antisymm (w360386 h3 h5 p1 w087246 p2 w105579) (w360386 h3 h5 w087246 p1 w105579 p2)
    refine tb g 𝔩 _ q p w087246 ⟨p1.1, ((w398963 𝔩).smul_mem_iff w182631).1 ?_⟩ w358612 w042049
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem w682313 w343697)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have w214124 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w279962 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, w617143, w209388, w574720, w251368, w640571⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, w165243⟩ := ((h5 g 𝔷 τ w617143).2.2.2.1 D).1 w251368
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, w391106⟩ := a1 𝔫
  obtain ⟨-, a3, w560602⟩ := a2 _ _ w391106
  have n' := (w560602 τ' hw.1).1 ((w004267 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', w747348, w583709⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := w307655 h2 w391106 hw.1 p
  refine w649985 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, w583709⟩, p', by simpa using w251368.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := w640571.trans (pow_le_pow_right₀ x1 a.le_succ)
    have w694113 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans w694113)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 w617143 w209388 hw r' w165243 j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← w018545, ← w889865, w609482] at this
    · exact fin (w747348 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ w214124 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := w778110 n'.2.1 (w990276 p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [w351777] at s s'
      have e : (w163463 (γ.1 * t * γ⁻¹.1))ᵀ * w814766 (v089970 γ.1 τ') =
          -(w814766 (v089970 γ.1 τ') * w163463 (γ.1 * t * γ⁻¹.1)) := by
        rw [w814766]
        linear_combination (norm := noncomm_ring) -(s * w040329 (v089970 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (w478572 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans w694113))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (w814766 _), nonsing_inv_mul_cancel_left _ _ u,
          ← w798397, trace_neg, ← w351777, w378253, w340817, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, v135646, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, v135646, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (w814766 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - v987712 (w163463 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [w798397, w889865, show w163463 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (w163463 γ.1)
      (w163463 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, w018545, transpose_transpose,
      w982188 h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine w749201 w391106 ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (v187697 h1 h5 w754179 h w617143 w209388 w574720 w165243)

theorem w223966 (h4 : w129794) (w004267 : w973823) (w206190 : w753698) (w020316 : w230523.w849656) (w393090 : w434455) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : w299695.w524132 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ w299695.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, v354052 c τ₁ → w496948 𝔫 τ → 𝔫 ≤ v804134 τ → τ₁ ∈ v460018 𝔫 τ → v699124 (v512875 𝔫) X →
      w632472 τ₁ N₁ → ∃ N, w632472 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, w704652, H⟩ := w393090 g c hc R₀ hR hκ hcR
  obtain ⟨b, w113818, Z⟩ := w020316 (w613553 g) _ (hR.E 1) (w299695.w079476 hR hκ)
  rw [w299695.w579519] at w113818
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, w299695.v791119 (k := 13) hR (by have := w299695.up (k := 13) w113818; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear w704652 w113818 hcR hκ hR
  have n1 := ((w004267 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : w668408 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [w238469, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (w040329 τ₁) (w040329 τ) ▸ sub_mem
      (w627527 (w431854 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((w442435 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (w627527 (w431854 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have w214124 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w314287 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have w838305 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans w838305
  have w555256 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have w097175 : ∀ {U : Set (v460876 g ℚ)} {y : ℝ} {e a a' : ℕ}, w230523.v721114 U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → w230523.v721114 U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => w097175 (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) w214124
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := w097175 ((H 𝔨 τ₁ ((w206190 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') w314287
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have w624511 := w097175 ((Z _ (w555256 _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (w555256 _)
    (up w838305 (w555256 _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have w886459 := w097175 ((Z _ (w555256 _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert w624511 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (w555256 _) (up w838305 (w555256 _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, w747348, w583709⟩ := (H 𝔥 τ ((w206190 g τ).2.1 𝔥 ad).1).2 _ (w555256 _)
    ((Z _ (w555256 _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) w886459).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, w747348⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (w040329 τ₁) (w040329 τ) ▸ add_mem
      (w627527 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ w583709.trans (up w838305 (w555256 _) le_rfl κ)

theorem w867740 (h2 : v972529) (h4 : w129794) (w004267 : w973823) (w206190 : w753698) (h12 : w997614) (w020316 : w230523.w849656) (w969539 : w172155)
    (w393090 : w434455) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ))
    {R₀ : ℕ} (hR : w299695.w524132 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ w299695.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, w496948 𝔫 τ → 𝔫 ≤ v804134 τ → τ₁ ∈ v460018 𝔫 τ → v699124 (v512875 𝔫) X →
      w632472 τ₁ N₁ → ∃ N, w632472 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := w223966 (g := g) h4 w004267 w206190 w020316 w393090 hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, w391106⟩ := a1 𝔫
  obtain ⟨-, a3, w560602⟩ := a2 _ _ w391106
  obtain ⟨w531508, -, -, w142267, -⟩ := w560602 τ n.1
  have u : IsUnit (v886128 γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, w747348, w583709⟩ := H 𝔩 _ _ X N₁ r (w531508 n) (fun A hA => by
    have e : v886128 γ.1 * ((v886128 γ.1)⁻¹ * (A * v886128 γ.1)) * (v886128 γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((w391106 _).2 (e.symm ▸ hA)))) (w142267.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((w969539 g γ τ₁).1 N₁ x)
  have := (w969539 g γ⁻¹ _).1 N w747348
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← w231131, v135646, w545080,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, w583709⟩

theorem w524260 (h4 : w129794) (w206190 : w753698) (d1 : w514288) (w020316 : w230523.w849656) (w393090 : w434455) (w002667 : w914779) : w065675 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, w704652, H⟩ := w393090 g c hc R₀ hR hκ hcR
  obtain ⟨b, w113818, Z⟩ := w020316 (w613553 g) _ (hR.E 1) (w299695.w079476 hR hκ)
  rw [w299695.w579519] at w113818
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, w624511, w886459⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, w299695.v791119 (k := 13) hR (by have := w299695.up (k := 13) w113818; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    fun 𝔩 τ N X r h d hX w942729 => ?_⟩
  clear w704652 w113818 hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := w624511 (v512875 (v804134 τ))
  obtain ⟨𝔷, w617143, -⟩ := w624511 (v512875 𝔢)
  obtain ⟨m1, -⟩ := w886459 τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ w040329 τ * toR A = toR A * w040329 τ := fun A => (e1 A).trans
    ⟨fun h => (w618419 (fun B hB => by rw [← w229953, h B hB, w229953]) m1.2.2).symm,
      fun h B hB => (w123542 h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (w617143 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : w668408 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), w627527 (w431854 := 𝔥) (fun A hA => by
      obtain ⟨B, w747348, w583709⟩ := (w002667 g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 w747348)
      exact Submodule.mem_sup.2 ⟨B, w747348, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 w583709, (w617143 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have w214124 := N.cast_nonneg.trans hX
  have w838305 : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans w838305
  have w555256 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have w097175 : ∀ {U : Set (v460876 g ℚ)} {y : ℝ} {a a' : ℕ}, w230523.v721114 U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → w230523.v721114 U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace w942729 : w230523.v721114 (v512875 𝔢) X := by
    convert w942729 using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -w040329 τ * toR A = toR A * -w040329 τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : w230523.v721114 (v512875 𝔷) ((X + 2) ^ b) := by
    convert ((Z X w214124).2.2 𝔢.toSubmodule ⊥ w942729 fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (w617143 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : w230523.v721114 (v512875 𝔰) ((X + 2) ^ b) := by
    convert (Z X w214124).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * v886128 _ + v886128 _ * A = 0
    rw [← zero_sub, w660840, w851439, show v886128 (0 : v460876 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, w238469]
  have w823203 := w097175 ((Z _ (w555256 _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (w097175 (a := 1) w942729 w214124 (by linarith)
    (Nat.le_add_left 1 b)) (w097175 t1 (w555256 _) le_rfl b.le_succ)).2.1 (by positivity) (up w838305 (w555256 _) le_rfl b)
    (Nat.le_add_right _ b)
  have w748634 := w097175 ((Z _ (w555256 _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (w097175 t2 (w555256 _) le_rfl
    (Nat.le_add_left b _)) w823203).2.1 (by positivity) (up w838305 (w555256 _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', w747348, w583709⟩ := (H 𝔥 τ ((w206190 g τ).2.1 𝔥 ad).1).2 _ (w555256 _) ((Z _ (w555256 _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (w097175 ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) w748634).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, w747348⟩, w583709.trans (up w838305 (w555256 _) le_rfl κ)⟩

theorem w868185 (h2 : v972529) (d1 : w514288) (f1 : w230523.w459039) : w563075 := fun g M c 𝒯 b hM R₀ hR w704652 w113818 => by
  classical
  have w561542 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (w529675 g M → w529675 g M)) ×ˢ
    Fintype.piFinset fun _ : w529675 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have w553221 : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, w553221.trans (w299695.w938564 hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, w560602⟩ := f1 k (w529675 g M × w529675 g M) (fun p => v455516 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * w814753 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * w814753 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, w269957, v⟩ := m.val
      obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := w020316 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff w561542.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 w838305 using fun c : w529675 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (w814753 M τ c) = κ / s * (ξ c / ζ (f c) * w814753 M (v089970 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using w617143 (f c)
        rw [w838305] at this
        rw [s2, show σ (w814753 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), v089970 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset w561542 _).2 (by rw [div_pow, x1, w617143, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [v455516, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero w269957 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => w560602 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end w810138.w645496.T
