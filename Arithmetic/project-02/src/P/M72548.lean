module
public import P.M72557
public import P.M09782
public import P.M67700
public import P.M53395

@[expose] public section

noncomputable section
namespace w439130.v875870
open w439130.V.w618655 w439130.v875870.w961165 w667230

section Bounds
variable {G : ℕ → ℕ}

private theorem w331226 (hG : w767388 G) (b : ℕ) : b < G b := by
  have := (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)
  omega

private theorem w507105 (hG : w767388 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := w331226 hG (G^[i] b)
    omega

private theorem w220548 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans ((Nat.le_add_right _ _).trans (w507105 hG m b')))

end Bounds

private theorem w077248 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R}
    (hx : w854558 g y x) (h : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem w266317 : w961165 := by
  intro hDF w205450 hFE G G' w513829 hL g k _ _ V q s 𝒜 w107538 K D φ κ h i hsize w197245 hU hK hκ hD hh O hO
  have hG : w767388 G := w513829.1
  obtain ⟨I, d, u, hd, ⟨c, w515693, hc⟩, hu, w573381⟩ :=
    hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • v633096 𝒜.τ) κ h O hU (𝒜.w817967 i) hK hκ hD hh.1 hO
  let y : Fin V.dim → V.K := 𝒜.t i ∘ I
  let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
  have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
  have w365541 : κ⁻¹ * φ = c * v511422 (fun j => w107538 j) y :=
    w564123 hFE (w205450 k V) w107538 w197245 hc
  have w336326 : κ ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    exact (div_ne_zero_iff.1 (hκ x hx).1).1
  have w018247 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have w277847 : c * v511422 (fun j => w107538 j) y ≠ 0 := w365541 ▸ mul_ne_zero (inv_ne_zero w336326) w018247
  have hc0 : c ≠ 0 := left_ne_zero_of_mul w277847
  have w632629 : v511422 (fun j => w107538 j) y ≠ 0 := right_ne_zero_of_mul w277847
  have w956409 : κ / φ * v511422 (fun j => w107538 j) y = c⁻¹ := by
    have hφ : φ = κ * (c * v511422 (fun j => w107538 j) y) := by
      rw [← w365541, ← mul_assoc, mul_inv_cancel₀ w336326, one_mul]
    rw [hφ]
    field_simp
  have hvc : 1 ≤ O.valuation c⁻¹ := by
    have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 w515693
    calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
  have w080892 : v511422 d' u = v511422 (fun j => w107538 j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
    w824334 w197245 d' u
  have hjm : v511422 (fun j => w107538 j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
    w505526 w197245 d' hd'
  have w083319 : v511422 d' u = v511422 d u := rfl
  rw [w083319] at w080892
  have key : κ / φ * h * (Matrix.of fun a j => w107538 j (u a) / u a).det =
      (h * v511422 d u / ∏ a, u a) * c⁻¹ := by
    rw [w603737, ← w956409]
    linear_combination (-(κ / φ * h * v511422 (fun j => w107538 j) u / ∏ a, u a)) * hjm +
      (-(h / (∏ a, u a) * (κ / φ * v511422 (fun j => w107538 j) y))) * w080892
  have hdim : V.dim ≤ g := by
    have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    have := hsize.1
    omega
  have w723954 : G^[G^[99] g] g ≤ G' g := by simpa only [Function.iterate_one, w126701] using w513829.2 g
  have w832365 : g + 6 ≤ G^[99] g := (by omega : g + 6 ≤ g + 99).trans (w507105 hG 99 g)
  have hle : ∀ m, m ≤ g + 6 → G^[m] g ≤ G' g := fun m hm =>
    (w220548 hG (hm.trans w832365) le_rfl).trans w723954
  refine ⟨u, fun a => ?_, ?_⟩
  · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
    · rw [hl]
      exact w077248 (hsize.2 i l) ((w507105 hG 0 g).trans (hle 0 (by omega)))
    · rw [hl]
      have w637352 : ∀ l j, w854558 (G^[6] g) 𝒜.τ (d' l (𝒜.τ j)) :=
        w284637 hG hL 𝒜.independent hdim w197245 (fun a => hsize.2 i (I a)) d' hd'
      have w240261 := w430485 hG hL 𝒜.independent
        (hdim.trans ((Nat.le_add_right _ _).trans (w507105 hG 6 g))) d' w637352
        (w077248 hh.2 ((Nat.le_add_right _ _).trans (w507105 hG 6 g))) L
      rw [← Function.iterate_add_apply] at w240261
      exact w077248 w240261 (hle _ (by omega))
  · rw [key, map_mul]
    exact one_le_mul w573381 hvc

end w439130.v875870
