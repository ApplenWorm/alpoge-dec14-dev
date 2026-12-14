import P.M65258
import P.M15162
import P.M35996

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w430892
  w439130.V.w618655

namespace w298259

theorem w014367 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {g r d : ℕ} (hr : r ≤ g) {h w162121 w812906 Sc L : ℝ}
    (w693242 : 0 ≤ w162121) (w285604 : 0 ≤ w812906) (hL : 1 ≤ L)
    (hSc : Sc ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((G g : ℝ) * (w162121 + w812906 + d)))))
    (hh : h ≤ (G (G g + 3 * g + 1) : ℝ) * (0 + w162121 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L) :
    h ≤ (G' g : ℝ) * (w162121 + w812906) + (G' (g + d) : ℝ) * L := by
  have hG := w513829.1
  have hlift := w513829.lift
  set A := G (G g + 3 * g + 1) with hA
  set M := (r + 1) * ((r + 1) * ((r + 1) * G g)) with hM
  have hsize : ∀ b, g ≤ b → A * M ≤ G^[5] b ∧ G g + 3 * g + 1 ≤ G^[3] b := by
    intro b hb
    have h1 : G g ≤ G^[1] b := by simpa using hG.w324033 (i := 1) (j := 1) le_rfl hb
    have h2 : g + 2 ≤ G^[1] b := (hG.w188650 g).trans h1
    have h3 : 3 * g + 1 ≤ G^[2] b := by
      have := hG.v904578 h2 h2
      nlinarith
    have hg' : G g + 3 * g + 1 ≤ G^[3] b := by
      have := hG.v707039 (hG.up h1 (by norm_num : 1 ≤ 2)) h3
      simpa [add_assoc] using this
    have hA' : A ≤ G^[4] b := hG.v073861 hg'
    have hr1 : r + 1 ≤ G^[1] b := by omega
    have w367731 : (r + 1) * (r + 1) ≤ G^[2] b := hG.v904578 hr1 hr1
    have w347094 : (r + 1) * ((r + 1) * (r + 1)) ≤ G^[3] b := hG.v904578 (hG.up hr1 (by norm_num)) w367731
    have hM' : M ≤ G^[4] b := by
      have := hG.v904578 w347094 (hG.up h1 (by norm_num : 1 ≤ 3))
      rw [hM]
      calc (r + 1) * ((r + 1) * ((r + 1) * G g)) = (r + 1) * ((r + 1) * (r + 1)) * G g := by ring
        _ ≤ _ := this
    exact ⟨hG.v904578 hA' hM', hg'⟩
  obtain ⟨h5, -⟩ := hsize g le_rfl
  have hc1 : A + A * M ≤ G' g := by
    have w133273 : A ≤ G^[5] g := hG.up (hG.v073861 (hsize g le_rfl).2) (by norm_num)
    exact hlift.le (hG.v707039 w133273 h5) (by norm_num)
  have w009678 : A * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by
    obtain ⟨w095809, hg3⟩ := hsize (g + d) (by omega)
    have hd : d ≤ G^[5] (g + d) := (Nat.le_add_left d g).trans (hG.w016201 5 _)
    have hB : G (G g + 3 * g + 1 + d) ≤ G^[6] (g + d) := by
      have w999239 : d ≤ G^[3] (g + d) := (Nat.le_add_left d g).trans (hG.w016201 3 _)
      exact hG.up (hG.v073861 (hG.v707039 hg3 w999239)) (by norm_num)
    exact hlift.le (hG.v707039 (hG.v904578 w095809 hd) hB) (by norm_num)
  have w780043 : (A : ℝ) + A * M ≤ G' g := by exact_mod_cast hc1
  have w730691 : (A : ℝ) * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by exact_mod_cast w009678
  have w384687 : (M : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (G g : ℝ))) := by
    rw [hM]; push_cast; ring
  have w671283 : Sc ≤ (M : ℝ) * (w162121 + w812906 + d) := by
    rw [w384687]; nlinarith [hSc]
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ G (G g + 3 * g + 1 + d) := Nat.cast_nonneg _
  calc h ≤ (A : ℝ) * (0 + w162121 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L := hh
    _ ≤ (A : ℝ) * (w162121 + M * (w162121 + w812906 + d)) + (G (G g + 3 * g + 1 + d) : ℝ) * L := by
        gcongr
        linarith
    _ ≤ ((A : ℝ) + A * M) * (w162121 + w812906) + ((A : ℝ) * M * d + G (G g + 3 * g + 1 + d)) * L := by
        have h1 : (A : ℝ) * M * d ≤ A * M * d * L := le_mul_of_one_le_right (by positivity) hL
        nlinarith [mul_nonneg w671926 w285604, mul_nonneg (mul_nonneg w671926 w646646) w285604]
    _ ≤ (G' g : ℝ) * (w162121 + w812906) + (G' (g + d) : ℝ) * L := by
        gcongr

theorem w170640 {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ w913095 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem w456594 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end w298259

open w827606 w298259 in
theorem w862549 : w298259 := by
  intro w290048 presentation G G' w513829 w080602 w690977 g F _ A r c X m n σ law hσ hX w451795 hsize w274796 w921115 P z hz hP
  obtain ⟨n₀, ρ, ω, w265480, f, hρ, span, closed, hΛ, hf⟩ := w398425 w290048 presentation c
  haveI : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  let S : w192698 := w192698.mk F r (Fin n₀) ρ hρ ω w265480 span closed v864631
  have w469651 : ∀ Q y, c.w806029 Q y → (Set.range Q.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
    intro Q y hQ
    have hy0 : y ≠ 0 := ((hf Q y).2 hQ).v915263
    refine ⟨fun h => (hX y hy0).2 ⟨Q, hQ, h⟩, fun h => ?_⟩
    obtain ⟨Q', hQ', hX'⟩ := (hX y hy0).1 h
    have e : f (.ofMul Q') = f (.ofMul Q) := w473788.v294081.v753664.ext ((hf Q' y).2 hQ') ((hf Q y).2 hQ)
    have e' : Q' = Q := by simpa using f.injective e
    exact e' ▸ hX'
  have w345899 := w660725 hf w469651
  obtain ⟨cc, hexpr, hcc⟩ := w080602 S g m n σ law hΛ hσ
    (fun y hy0 hy => by
      obtain ⟨Q, hQ, -⟩ := (hX y hy0).1 hy
      exact ⟨f (.ofMul Q), (hf Q y).2 hQ⟩)
    (fun P₁ Q₁ x y hP₁ hQ₁ hx hy => by
      obtain ⟨P', rfl⟩ : ∃ P', f (.ofMul P') = P₁ := ⟨(f.symm P₁).toMul, by simp⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', f (.ofMul Q') = Q₁ := ⟨(f.symm Q₁).toMul, by simp⟩
      have h := w451795 P' Q' x y ((w345899 P').1 hP₁) ((w345899 Q').1 hQ₁) ((hf P' x).1 hx) ((hf Q' y).1 hy)
      refine ⟨h.1, fun j l hjl => ?_⟩
      have := (hf (P' * Q'⁻¹) _).2 (h.2 j l hjl)
      rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg] at this)
    hsize w274796 w921115
  rcases w690977 S (G g + 3 * g + 1) (r + 1) (Fin m) σ cc hσ hexpr (by show Fintype.card (Fin m) + r + (r + 1) ≤ _; simp only [Fintype.card_fin]; omega)
    (fun i => (w274796 i).trans (by omega)) (fun i b l => (hcc i b l).1.trans (by omega)) z (f (.ofMul P))
    ((hf P _).2 hz) ((w345899 P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨v576004 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [w901920, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← w345899, ofMul_mul, map_add]
      exact hb _ ((w901920 f H b).1 hb')
  · have h0 : S.ω.w166049 z = 0 := w767303 hΛ z
    rw [h0] at hz'
    refine .inr (w014367 w513829 (by omega : r ≤ g)
      (Finset.sum_nonneg fun i _ => w170640 (σ i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => w170640 (law j l))
      (w456594 F) ?_ hz')
    calc ∑ a, ∑ b, ∑ l, w913095 (cc a b l)
        ≤ ∑ _a : Fin (r + 1), ∑ _b : Fin (r + 1), ∑ _l : Fin (r + 1), (G g : ℝ) *
          (∑ i, w913095 (σ i) + ∑ j, ∑ l, w913095 (law j l) + (finrank ℚ F : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => (hcc a b l).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem w165217 : w155724 := by
  intro w290048 cut presentation F _ A r c X hX
  obtain ⟨n', σ, w845741, hσ⟩ := cut F A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, -, -, hΛ, hf⟩ := w827606.w398425 w290048 presentation c
  have hsplit : ∀ y : Fin (r + 1) → v864631, (∀ i, aeval y (Fin.append ρ σ i) = 0) ↔
      (∀ i, aeval y (ρ i) = 0) ∧ ∀ i, aeval y (σ i) = 0 := fun y =>
    ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd n' i), fun i => by simpa using h (Fin.natAdd n i)⟩,
      fun h i => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i
        | right i => simpa using h.2 i⟩
  refine ⟨n + n', G.n, Fin.append ρ σ, G.law, fun i => ?_, fun y hy0 => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hρ i
    | right i => simpa using w845741 i
  · rw [hsplit]
    constructor
    · rintro ⟨w751302, w029413⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hy0
      obtain ⟨Q, hQ⟩ : ∃ Q : G.v294081 v864631, Q.v753664 y :=
        w473788.v294081.w345183 (ω := ω) hρ w751302 ⟨o, hΛ o, ho⟩
      have hc : c.w806029 (f.symm Q).toMul y := (hf _ y).1 (by simpa using hQ)
      exact ⟨_, hc, (hσ _ y hc).2 w029413⟩
    · rintro ⟨Q, hQ, w216735⟩
      have hQ' := (hf Q y).2 hQ
      exact ⟨fun i => hQ'.v754373 hρ i, (hσ Q y hQ).1 w216735⟩
  · intro P Q x y _ _ hx hy
    have hx' := (hf P x).2 hx
    have hy' := (hf Q y).2 hy
    refine ⟨G.complete v864631 _ _ x y hx' hy', fun j l hjl => (hf _ _).1 ?_⟩
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
    exact G.sound v864631 _ _ x y hx' hy' j l hjl

end w630365
