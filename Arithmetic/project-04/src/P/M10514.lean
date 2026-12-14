module
public import P.M54292
public import P.M72718
public import P.M02668

@[expose] public section

noncomputable section
namespace w439130.v875870
open w351061 NumberField Module Height w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v875870.w474686

private theorem w442875 {e e' : ℕ} {ι R : Type} [CommRing R] {x : ι → R} (hx : w536890 e' x)
    (h : e' ≤ e) : w536890 e x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, w573381⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, w573381⟩

private theorem w375884 {H h Λ B C d m L K : ℝ} (hB : H ≤ B * (d + h)) (h₁ : h ≤ m * Λ + 2 * d * L)
    (h₂ : -(2 * d * L) ≤ m * Λ) (hB₀ : 0 ≤ B) (hd : 0 ≤ d) (hm : 1 ≤ m) (hL : 0 ≤ L) (hLK : L ≤ K)
    (w536209 : B * m ≤ C) (hBK : B * (K + K + 1) ≤ C) (hKC : K + K + 1 ≤ C) : H ≤ C * (Λ + d * C) := by
  have hH : H ≤ B * d * (1 + 2 * L) + B * (m * Λ) := by nlinarith [mul_le_mul_of_nonneg_left h₁ hB₀]
  have w482950 : B * (1 + 2 * L) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * L ≤ K + K + 1) hB₀) hBK
  have hC : 1 ≤ C := by linarith
  have e₁ : B * d * (1 + 2 * L) ≤ d * C := by nlinarith [mul_le_mul_of_nonneg_left w482950 hd]
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · have e₂ : B * (m * Λ) ≤ C * Λ := by nlinarith [mul_le_mul_of_nonneg_right w536209 hΛ]
    have e₃ : d * C ≤ d * C * C := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hd (by linarith : (0 : ℝ) ≤ C))]
    nlinarith
  · have e₂ : B * (m * Λ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB₀ (by nlinarith)
    have e₄ : m * Λ ≤ Λ := by nlinarith
    have e₅ : 2 * d * L ≤ d * (C - 1) := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * L ≤ C - 1) hd]
    have e₆ : 0 ≤ C * (Λ + d * C - d) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem w936012 : w474686 := by
  intro hl G G' hL hS hT hH g P T q s m t a σ hP hs hm₀ w575453 ht ha hσ h₀ hind w114966 F _ _ z hz
  have hG : w767388 G := hL.1
  have le' : ∀ {i x : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hL.le hx hi
  have h₈ : G^[8] g ≤ G' g := le' le_rfl (by norm_num)
  have w585657 : w845992 (G^[8] g) (P.x ∘ T) z := fun f hf => w544671 z hz h₈ hf
  rcases w734658 hG hS hH hP hσ h₀ hind z w585657 with hE | hB
  · exact Or.inl (w442875 hE h₈)
  refine Or.inr fun c hc => ?_
  have hg₁ : g + 1 ≤ G^[1] g := hG.v269580 g
  have hN₃ : G (G (g + 1)) ≤ G^[3] g := hG.v073861 (hG.v073861 hg₁)
  have w830813 : w845992 (G (G (g + 1))) (P.x ∘ T) z :=
    fun f hf => w544671 z hz (le' hN₃ (by norm_num)) hf
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hg' : g ≤ G' g := le' (hG.w016201 0 g) (by norm_num)
  have w048693 : G g ≤ G' g := le' (i := 1) le_rfl (by norm_num)
  have mem : ∀ {x : P.K}, w854558 g (P.x ∘ T) x → x ∈ z.A := fun hx => w544671 z hz hg' hx
  have w561228 : ∀ {x : P.K}, w854558 g (P.x ∘ T) x → x⁻¹ ∈ z.A :=
    fun hx => w544671 z hz w048693 (hS.1 E g _ _ hx hx).2.2.2.1
  have hb : ∀ (w : w877358 F) l, w.norm ((z.val ∘ σ) l * (fun i => z.val (a i)) (c w) ^ m) ≤
      w.bound (v038148 (G (G (g + 1)))) := fun w l => by
    have h := w318439 hl hG hS hT hP hs w575453 ht (fun i => (ha i).2) hσ w114966 z w830813 w (c w) (hc w) l
    rwa [v939105 z (mem (hσ l)) (pow_mem (mem (ha _).2) m), v855644 z (mem (ha _).2)] at h
  have w645331 : z.val (σ 0) ≠ 0 := (v122144 z (mem (hσ 0)) (w561228 (hσ 0)) h₀).2
  have hβ : ∀ i, z.val (a i) ≠ 0 := fun i => (v122144 z (mem (ha i).2) (w561228 (ha i).2) (ha i).1).2
  obtain ⟨h₁, h₂⟩ := w709900 hl (z.val ∘ σ) (fun i => z.val (a i)) c _ w645331 hβ hb
  have w076243 : (G (G (g + 1))).factorial ≤ G^[4] g := hG.v435866 hN₃
  have hLK : Real.log ((v038148 (G (G (g + 1))) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast w076243)
  have hK₁ : G^[4] g + G^[4] g + 1 ≤ G^[6] g :=
    hG.v707039 (hG.v707039 le_rfl le_rfl) (by have := hG.w877084 5 g; omega)
  have hKC : G^[4] g + G^[4] g + 1 ≤ G' g := le' hK₁ (by norm_num)
  have hBK : G^[8] g * (G^[4] g + G^[4] g + 1) ≤ G' g :=
    le' (hG.v904578 le_rfl (hG.up hK₁ (by norm_num))) (by norm_num)
  have w536209 : G^[8] g * m ≤ G' g :=
    le' (hG.v904578 le_rfl (hG.up (w575453.trans (hG.w016201 0 g)) (by norm_num))) (by norm_num)
  exact w375884 hB h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hm₀)
    (Real.log_natCast_nonneg _) hLK (by exact_mod_cast w536209) (by exact_mod_cast hBK) (by exact_mod_cast hKC)

end w439130.v875870
