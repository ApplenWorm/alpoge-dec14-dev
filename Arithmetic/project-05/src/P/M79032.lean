module
public import P.M57073
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892.w651656
open MvPolynomial w439130.V.w618655

variable (S : w192698) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem w725295 {τ τ' K F : Type} [CommRing K] [CommRing F] (φ : K →+* F) (e : τ → τ')
    (he : Function.Injective e) {y : τ' → F} {w : τ → K} (hw : ∀ t, φ (w t) = y (e t)) {x : K} {g : ℕ}
    (h : w854558 g w x) : w854558 g y (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective he) (by rw [h0, map_zero])
  · rw [aeval_rename]
    have hc : ((fun o : Option τ' => o.elim (φ x) y) ∘ Option.map e) = fun o : Option τ => φ.toIntAlgHom (o.elim x w) := by
      funext o; cases o <;> simp [hw]
    rw [hc, ← comp_aeval_apply, hz, map_zero]

theorem w278649 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) {g : ℕ} {θ : S.k} (hS : S.w534570 g θ)
    (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1)))
    (w512847 : S.w470033 g Z w737203 ζ T₀) (δ : S.G.v294081 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hδ : S.w470033 g δ o b T) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω)
    (w972207 : Fin (S.r + 1) → Ω) (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).v753664 w972207) (hxo : w972207 w737203 = 1)
    (hyi : AlgebraicIndependent ℚ (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    let y := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
    (∀ l, w854558 (G^[4] g) y (i₀ (ζ l))) ∧ (∀ l, w854558 (G^[4] g) y (i₁ (b l))) ∧
      (∀ l, w854558 (G^[4] g) y (w972207 l)) ∧
      ∀ p : MvPolynomial T₀ ℤ, v992012 g p → aeval (fun s : T₀ => i₀ (ζ s)) p ≠ 0 →
        w854558 (G^[4] g) y (aeval (fun s : T₀ => i₀ (ζ s)) p)⁻¹ := by
  intro y
  have hR : v074912.v801307 G := hT.1.2.1
  have hζ : ∀ l, w854558 g y (i₀ (ζ l)) := fun l =>
    w725295 i₀.toRingHom Sum.inl Sum.inl_injective (fun _ => rfl) (w512847.2.2.2 l)
  have hb : ∀ l, w854558 g y (i₁ (b l)) := fun l =>
    w725295 i₁.toRingHom Sum.inr Sum.inr_injective (fun _ => rfl) (hδ.2.2.2 l)
  have h4 : g ≤ G^[4] g := hG.w016201 4 g
  refine ⟨fun l => (hζ l).mono h4, fun l => (hb l).mono h4, fun l => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨-, z, -, hPz, hzs⟩ := w192698.w630790 S hR hG hS hyi
      (S.G.w508735 S.homogeneous (i₀.restrictScalars S.k) w512847.2.1)
      (S.G.w508735 S.homogeneous (i₁.restrictScalars S.k) hδ.2.1) hζ hb
    obtain ⟨u, -, hu⟩ := hPz.w317189 hxh
    have hxl : ∀ m, w972207 m = u * z m := fun m => by simpa using congrFun hu m
    have w333658 : z w737203 ≠ 0 := fun h => by simpa [h] using (hxl w737203).symm.trans hxo
    have hu' : u = (z w737203)⁻¹ := eq_inv_of_mul_eq_one_left ((hxl w737203).symm.trans hxo)
    have h1 : 1 ≤ G^[3] g := (Nat.le_add_left 1 g).trans (by have := hG.w877084 3 g; omega)
    have hd := w192698.w872400 hR hyi z hzs (a := X l) (b := X w737203) ((w721313 l).mono h1)
      ((w721313 w737203).mono h1) (by simpa using w333658)
    rw [hxl, hu', inv_mul_eq_div]
    have e : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    rw [e]
    simpa using hd
  · have w688451 : 2 ≤ G g := by have := hG.w188650 g; omega
    have hy : ∀ i, w854558 (G g) y (y i) := fun i =>
      ⟨X none - X (some i), sub_ne_zero.2 fun h => by simpa using X_injective h,
        ((w721313 _).v121055 (w721313 _)).mono w688451, by simp⟩
    have w839725 : g ≤ G g := (hG.v269580 g).le
    have w713276 : aeval y (rename Sum.inl p) ≠ 0 := by
      rw [aeval_rename]; exact hp0
    have hd := w192698.w872400 hR hyi y hy (a := 1) (b := rename Sum.inl p) (w002415 _)
      ((hp.rename _).mono w839725) w713276
    rw [aeval_rename, map_one, one_div] at hd
    exact hd.mono (hG.w324033 (i := 2) (j := 4) (by norm_num) le_rfl)

end w387988.w430892.w651656
