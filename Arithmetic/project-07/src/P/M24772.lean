module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma w188650 (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma w714727 (hG : w767388 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w188650 hG (G^[i] b)
  omega

private lemma w324033 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => w714727 hG k b') hij)

private lemma w744741 (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have w462571 : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), w462571, hG.1 hx⟩

private lemma w968797 (hG : w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (w324033 hG hij le_rfl)

end Bounds

section w991617

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, w586498 hb hg, hH⟩

private lemma w247473 {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : w133511 g y S) (hg : g ≤ g') :
    w133511 g' y S :=
  ⟨h.1.trans hg, fun x hx => w968506 (h.2 x hx) hg⟩

private lemma w011160 {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : w133511 g y S) (hT : T ⊆ S) :
    w133511 g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma w288584 {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : w133511 g y S) (hT : w133511 g' y T) : w133511 (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [w968506 (hS.2 x h) (Nat.le_add_right _ _), w968506 (hT.2 x h) (Nat.le_add_left _ _)]

private lemma w587752 {g g' : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : v686540 g X y c w) (hg : g ≤ g') : v686540 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w968506 (h.size.1 j) hg,
    fun l => w968506 (h.size.2.1 l) hg, fun i => w968506 (h.size.2.2 i) hg⟩

private lemma w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : w739731 e r t) (he : e ≤ e') : w739731 e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end w991617

section Values
variable {K F : Type} [Field K] [Field F]

private lemma w557432 (z : v294081 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold v294081.val; simp [h]

private lemma v767216 (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]; exact map_zero z.φ

private lemma v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem _)]; exact map_one z.φ

private lemma v422543 (z : v294081 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [w557432 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma w437731 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : w693344 d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold w693344
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private lemma w562100 {G : ℕ → ℕ} (hG : w767388 G) (gate : w284779 G) {g : ℕ} {X : v386368} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : v686540 g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, w854558 g y (ξ β i))
    (w713276 : ∀ β, w693344 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : v294081 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          w739731 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ w513829 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (w693344 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [w693344, Matrix.det_isEmpty, v511997]
    have h0 : w449595 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [w449595]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have w522544 : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have w688451 : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (w188650 hG g₂)
    have w632629 : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [w564298 F])) w513829
    have := mul_pos (mul_pos w522544 hd) w632629
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ w713276

private lemma v005872 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have w702372 : ∀ k, g ≤ G^[k] g := fun k => w968797 hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := w188650 hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have w570789 : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => w968797 hG (i := 1) (le_refl (G g)) hk
  have w079641 : G (G g) ≤ G^[2] g := le_rfl
  have w166225 : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (w744741 hG (w702372 3) (w744741 hG (w702372 2) (w744741 hG l1 (w702372 1)).2.2.1).2.1).1
  have w285968 : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (w744741 hG (w744741 hG w166225 w166225).2.2.2 (w744741 hG w166225 w166225).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (w744741 hG (w744741 hG (w570789 2 (by omega)) w079641).2.1 (w968797 hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (w744741 hG (w570789 4 (by omega)) a2).1
    have w560602 := (w744741 hG (w968797 hG l1 (by omega : 1 ≤ 4)) (w968797 hG l1 (by omega : 1 ≤ 4))).1
    have w531508 := (w744741 hG a3 w560602).2.1
    convert w531508 using 2; ring
  · have a1 := (w744741 hG (w570789 2 (by omega)) w079641).1
    have a3 := (w744741 hG (w968797 hG a1 (by omega : 3 ≤ 5)) (w744741 hG w166225 w166225).2.2.2).1
    have w560602 := (w744741 hG a3 w285968).1
    have w583709 := (w744741 hG (w744741 hG (w702372 1) (w702372 1)).2.1 (w702372 2)).1
    have w810668 := (w744741 hG (w744741 hG w583709 w583709).1 (w570789 4 (by omega))).1
    have c1 := (w744741 hG w560602 (w968797 hG w810668 (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (w744741 hG (w968797 hG w166225 (by omega : 4 ≤ 6)) (w968797 hG (w744741 hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (w744741 hG w285968 (w968797 hG l1 (by omega : 1 ≤ 6))).2.1
    have w560602 := (w744741 hG a2 a3).1
    convert w560602 using 2; ring

theorem w694943 : w572251 := by
  intro compare G G' hL w080602 w129731 contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n w107538 T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have w839725 : g + 2 ≤ G^[1] g := w188650 hG g
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, w765223, hFc, w146114, w580810, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n w107538 T₀ hT B u hnB hu hj
  have w875129 : w133511 (G g) y S := w011160 hFc w580810
  obtain ⟨w619187, w203289, hR1⟩ := w129731 E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => w968506 (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ w875129
    (fun f hf => hS.base ▸ w146114 f hf)
  let B' := {p : B × (Fin X.s → Fin n) // w693344 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have w378092 := v005872 hG g
  set w586492 := g + g * (g + 1) ^ g
  have w998055 : g ≤ w586492 := Nat.le_add_right _ _
  have hB' : card B' ≤ w586492 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ w586492 := Nat.le_add_left _ _
  obtain ⟨w811655, hFg, hgate⟩ := w562100 hG gate (w587752 hS w998055) B' ξ hB'
    (fun β i => w968506 (hu _ _) w998055) (fun β => β.2)
  have w560175 : w586492 ≤ G w586492 := by have := w188650 hG w586492; omega
  obtain ⟨w568107, w392273, w043364⟩ := w129731 E (G w586492) (γ ⊕ μ) (Sum.elim c w) w811655
    ⟨by change card τ ≤ G w586492; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [w968506 (hS.size.1 j) (by omega), w968506 (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (w693344 w107538 (u a)))
  have w406998 : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have w026434 : ∀ a, ι (w693344 w107538 (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (w693344 w107538 (u a))) (Finset.mem_univ a))
  have w814983 : ∀ x ∈ V, w854558 g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have w963781 : w133511 (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact w968506 (w814983 x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact w968506 (w080602.1 E g x x (w814983 x hxV) (w814983 x hxV)).2.2.2.1 (by omega)
  set g₁ := w586492 + 2 * (g + 1) + G (G w586492) * (g + 1)
  have w614938 : G g + G (G g) + G w586492 + G (G w586492) + (2 * (g * g + g) + G g) ≤ G' g :=
    w378092.2.1.trans ((w324033 hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have w924829 : g₁ ≤ G^[8] g := w378092.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((w744741 hG w924829 w924829).2.2.2).trans ((w324033 hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨w765223 ∪ w619187 ∪ w811655 ∪ w568107 ∪ (V ∪ V.image (·⁻¹)),
    w247473 (w288584 (w288584 (w288584 (w288584 hFc w203289) hFg) w392273) w963781) w614938, ?_⟩
  intro F _ _ g' r hg' hr z J hz w513829 w277847 w976717 a b hab
  have w100591 : ∀ f ∈ w765223, f ∈ z.A := fun f h => hz f (by simp [h])
  have w922698 : ∀ f ∈ w619187, f ∈ z.A := fun f h => hz f (by simp [h])
  have w931373 : ∀ f ∈ w811655, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ w568107, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := by omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w463900 := w564298 F
  have hM2 : 2 ≤ G' g' := by
    have := w188650 hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((w324033 hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have w354958 : M ≤ J := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ J := w513829
  have hJ1 : 1 ≤ J := hM1.trans w354958
  have w060380 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (w552000 _) hM1).trans (w277847 j)
  have w687996 : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => w277847 j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have w119855 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z w922698 f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) w119855
      _ = G (G g) * (g + 1) * J := by ring
  have w209319 : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast w875129.1) (by positivity)
  have w184215 : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast w378092.1.trans ((w324033 hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have w740289 : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left w354958 hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 w209319) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right w184215 (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (w693344 w107538 (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z w100591).1
    (fun β => v422543 z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (w026434 β)).1 (hzV _ (w026434 β)).2)
    (fun β i => v422543 z ((map_ne_zero ι).mpr (w437731 (hj β).1 i)) (hzV _ (w406998 β i)).1
      (hzV _ (w406998 β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, w713276, h1, h2⟩ := (hcon F z w100591).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => w713276 (by rw [show w693344 X.D (ι ∘ u β ∘ e) = 0 from h0, v767216])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set w961463 := w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have w596599 : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ w961463 := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left w740289 hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * w961463 := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (w744741 hG (w924829.trans (w324033 hG le_rfl hgg')) (w968797 hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (w744741 hG a1 a1).2.2.2.trans ((w324033 hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have w800429 : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G w586492) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G w586492) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J w931373
    (le_trans (mul_le_mul_of_nonneg_right w800429 (by linarith)) w513829)
    (fun j => le_trans (mul_le_mul_of_nonneg_right w800429 (w552000 _)) (w277847 j))
    (fun f hf => by
      have h := w043364 F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have w890153 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => w060380 j
          _ = card γ * J := by simp
      have w221939 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => w976717 l
          _ = card μ * J := by simp
      have w500086 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G w586492) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G w586492) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G w586492) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right w500086 (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G w586492) * (g + 1) * J := by ring)
    a' b' w596599
  exact w652693 hrel hG₁

end w439130.V.w618655.Field
