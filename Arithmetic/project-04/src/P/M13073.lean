module
public import P.M19932
public import P.M11430

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828

section Values
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

private theorem w084335 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [w557432 z (z.A.mul_mem ha hc), w557432 z ha, w557432 z hc, ← map_mul]
  rfl

private theorem w858737 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [w557432 z (z.A.pow_mem ha n), w557432 z ha, ← map_pow]
  rfl

private theorem w566193 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

end Values

private theorem w587092 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (S : ℕ) :
    0 ≤ w542240 w S := by
  unfold w542240
  split_ifs <;> positivity

variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem w144559 (hG : w767388 G) (w778637 : v518328.w249398 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : w369756 P m k u f) (w240261 : v686540 P T g₁ m k u f)
    {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) (hz : w845992 (G g₁) (P.x ∘ T) z)
    (w : AbsoluteValue F ℝ) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.w965591 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, ∃ N' : ℕ, 0 < N' ∧ N' ≤ G g₁ ∧
        w (N' : F) * w (z.val (f i)) ≤
          w542240 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.w965591 (u ∘ I))) ^ m) := by
  classical
  have hgen : ∀ {c : P.K}, w854558 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    w544671 z hG hz hc
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b' : Fin (P.M + 1) => w (z.val (P.x b')))
  have hxb := w121472 z hG hz (w240261.coord b).1 (w240261.coord b).2 (P.x_ne b)
  have w286500 : 0 < w (z.val (P.x b)) := w.pos hxb.2
  let S := {I : Fin P.n → Fin t // P.w965591 (u ∘ I) ≠ 0}
  have : Nonempty S := by
    obtain ⟨I, hI⟩ := w579053 hF
    exact ⟨⟨I, hI⟩⟩
  obtain ⟨⟨I, hI0⟩, hI⟩ := Finite.exists_max (fun I' : S => w (z.val (P.w965591 (u ∘ I'.1))))
  have w513829 := w121472 z hG hz (w240261.jac I I).1 (w240261.jac I I).2.1 hI0
  have w281186 : 0 < w (z.val (P.w965591 (u ∘ I))) := w.pos w513829.2
  refine ⟨b, I, hI0, hb, fun i => ?_⟩
  by_cases hfi : f i = 0
  · refine ⟨1, one_pos, le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g₁), ?_⟩
    rw [hfi, w566193, map_zero, mul_zero]
    exact mul_nonneg (w587092 w _) (by positivity)
  have hf := w121472 z hG hz (w240261.sec i).1 (w240261.sec i).2 hfi
  have w617967 : 0 < w (z.val (f i)) := w.pos hf.2
  let E : w198150 := w198646 P T hind
  let a : Fin (P.M + 1) ⊕ S → E.K :=
    Sum.elim (fun i' => P.x i' / P.x b) (fun I' => P.w965591 (u ∘ I'.1) / P.w965591 (u ∘ I))
  let c : Unit → E.K := fun _ => P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i
  let : Fintype S := Fintype.ofFinite S
  have w560680 : Fintype.card S ≤ t ^ P.n := by
    refine (Fintype.card_le_of_injective (Subtype.val : S → (Fin P.n → Fin t))
      Subtype.val_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard := w240261.card
  have hτ : Fintype.card E.τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have w741467 : E.w889322 g₁ a := by
    refine ⟨hτ, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (i' | I')
      exacts [w240261.ratio i' b, (w240261.jac I I'.1).2.2]
  have hfc : E.w889322 g₁ c := by
    refine ⟨hτ, ?_, fun _ => w240261.quot I b i⟩
    rw [Fintype.card_unit]
    omega
  have w107972 : ∀ O : ValuationSubring (AlgebraicClosure E.K),
      (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → (∀ l, algebraMap E.K _ (a l) ∈ O) →
      ∃ l, 1 ≤ O.valuation (algebraMap E.K _ (c l)) := by
    intro O hQ ha
    let w848696 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have w686030 : ∀ q : ℚ, (q : P.K) ∈ w848696 := fun q =>
      ValuationSubring.mem_comap.2 (by convert hQ q using 1; exact map_ratCast _ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ w848696 := fun i' => ValuationSubring.mem_comap.2 (ha (Sum.inl i'))
    have hI₀ : ∀ I' : Fin P.n → Fin t, P.w965591 (u ∘ I') ≠ 0 →
        P.w965591 (u ∘ I') / P.w965591 (u ∘ I) ∈ w848696 := fun I' h =>
      ValuationSubring.mem_comap.2 (ha (Sum.inr ⟨I', h⟩))
    have hmem := ValuationSubring.mem_comap.1 (w660695 hF w848696 w686030 b hb₀ I hI0 hI₀ i)
    refine ⟨(), w527509 O ?_ ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap P.K (AlgebraicClosure P.K)).injective).2 ?_
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi
    · change (algebraMap P.K (AlgebraicClosure P.K)
        (P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact hmem
  have w225198 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | ⟨I', hI'⟩)
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, w084335 z (hgen (w240261.coord i').1) (hgen (w240261.coord b).2), hxb.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one w286500).2 (hb i')
    · change w (z.val (P.w965591 (u ∘ I') / P.w965591 (u ∘ I))) ≤ 1
      rw [div_eq_mul_inv, w084335 z (hgen (w240261.jac I' I').1) (hgen (w240261.jac I I).2.1), w513829.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one w281186).2 (hI ⟨I', hI'⟩)
  obtain ⟨N', hN'le, w675039, l, hN'⟩ := w778637 E g₁ _ Unit a c w741467 hfc w107972 F z w hz w225198
  refine ⟨N', w675039, hN'le, ?_⟩
  have hxA := hgen (w240261.coord b).1
  have w817069 := hgen (w240261.jac I I).1
  have hN2 :
      w (N' : F) ≤ w542240 w (G g₁) * w (z.val (P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i)) := hN'
  have hc : z.val (P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i) =
      z.val (P.x b) ^ k * z.val (P.w965591 (u ∘ I)) ^ m * (z.val (f i))⁻¹ := by
    rw [div_eq_mul_inv, w084335 z (z.A.mul_mem (z.A.pow_mem hxA k) (z.A.pow_mem w817069 m))
      (hgen (w240261.sec i).2), w084335 z (z.A.pow_mem hxA k) (z.A.pow_mem w817069 m),
      w858737 z hxA, w858737 z w817069, hf.1]
  rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀] at hN2
  calc w (N' : F) * w (z.val (f i))
      ≤ w542240 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.w965591 (u ∘ I))) ^ m *
          (w (z.val (f i)))⁻¹) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hN2 w617967.le
    _ = w542240 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.w965591 (u ∘ I))) ^ m) := by
      field_simp

end w439130.w056610.w142954
