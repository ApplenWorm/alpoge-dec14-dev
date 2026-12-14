module

public import P.M44470

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open v900361

lemma w683829 (m l : ℕ) : Nonempty (v188849 m × v188849 l ≃+ v188849 (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (v188849 m × v188849 l) (v188849 (m + l)) (by simp)).toAddEquiv⟩

variable {k : w016332} {w824431 : w142268} {P : v037641}
lemma w211561 (h : w478944 k w824431 P) : (P.w196953 k).Flat 1 (1 + k.e * P.I₁) P.w741821 :=
  ⟨le_rfl, by simpa [v037641.w196953] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [v037641.w196953]; rw [if_neg (by omega), if_pos b']⟩
lemma w208438 (h : w478944 k w824431 P) : (P.w196953 k).Flat (P.i₁ k) (P.w951392 k) P.w592014 := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold v037641.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [v037641.w196953]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold v037641.i₁; omega
    simp only [v037641.w196953]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma w957237 (r) : (P.w196953 k).Flat (P.w951392 k + 1) r P.h := by
  have : P.i₁ k ≤ P.w951392 k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [v037641.w196953] <;> split_ifs <;> omega

lemma w081356 (h : w478944 k w824431 P) (X : w339253 w824431.x w824431.C w824431.C₂) (Y : v820467 w824431.e' w824431.x w824431.C w824431.C₃) (hK : 0 < w824431.K) {φ}
    (hφ : w448583 (w824431.x + 1) w824431.K P.C₀ P.C₀' w824431.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.w464435 * card (P.w935681 k) + (P.π + (P.w392597 + (P.w816339 * 2 + P.w342685)))) (h2 : card J₂ ≤ P.W₀ + P.w103826)
    (h3 : card Kv ≤ P.w188269 k) (i) (hi : P.w951392 k + 1 ≤ i) (hr : i + (P.w279451 k w824431).f670928 ≤ P.r k w824431) :
    @Box _ _ (P.w117315 k w824431 φ) (P.w196953 k) P.h i (P.w279451 k w824431) _ (both
      (w362597 (T := P.T) (J := J₁) (w613442 := Fin P.T ⊕ Fin P.T) (Kv := v188849 (P.l + 1)))
      (both (w362597 (J := J₂) (w613442 := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (w489190 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.w219224))) (w613442 := Fin (P.w219224 - 2)) (Kv := Fin 2)))) := by
  let _ := P.w117315 k w824431 φ
  have env : w038836 (P.w117315 k w824431 φ) (P.w196953 k) w824431.x w824431.C P.T P.h (P.w951392 k + 1) (P.r k w824431) P.v₀ w824431.K P.n :=
    ⟨w957237 _, h.w023185, h.w744651, h.w330657, h.w291764, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.w117944 a b).mono Val.w026539, h.w252284, h.w736149, h.w023526, h.w605161⟩
  have e : (P.w279451 k w824431).f670928 = 3 * P.v080436 + 0 + (3 * P.v080436 + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J w613442 Kv : Type} (x : v188849 P.T → J × ((Bool ⊕ w613442) ⊕ Kv) → F), w849728 (w362597 x) :=
    fun x => w849728.v777704 _
  have sc : ∀ x, w849728 (w489190 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.w219224))) (w613442 := Fin (P.w219224 - 2))
    (Kv := Fin 2) x) := fun x => w849728.v227210 fun _ => w849728.v227210 fun _ => w849728.v777704 _
  have w747348 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.v080436 hi (by omega) rfl h.w083317 h.w529538 h.w566908 h.w324637 h.w320195
    J₁ (Fin P.T ⊕ Fin P.T) (v188849 (P.l + 1)) h1 (by simp) (by simp)
  have w583709 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.v080436 + 0)) _ (P.T + P.T) _ P.v P.v080436 (by omega) (by omega) rfl h.w606293 h.w638747
    h.w489281 h.w324637 h.w320195 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have w462446 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.v080436 + 0) + (3 * P.v080436 + 0)) P.W₃ P.w219224 P.kt P.z P.lam P.v (by omega)
    (by omega) h.w865680 h.w196100 h.w401455 h.w688768 h.w461860 h.w372952 h.w071323 h.w283371 h.w069990 (Fin P.W₃) (Fin (2 ^ (2 * P.w219224)))
    (Fin (P.w219224 - 2)) (Fin 2) (by simp) (by simp) (by have := h.w930564; simp; omega)
  exact w747348.both (w583709.both w462446 (sp (ι := Unit)) sc ((w957237 (P.r k w824431)).v121055 (by omega) (by omega) (by
    change _ + (3 * P.v080436 + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((w957237 (P.r k w824431)).v121055 hi (by omega) hr)

lemma v205952 (h : w478944 k w824431 P) (L : v752461 k.a k.e k.K k.n₀) (X : w339253 w824431.x w824431.C w824431.C₂) (Y : v820467 w824431.e' w824431.x w824431.C w824431.C₃)
    (hK : 0 < w824431.K) {φ} (hφ : w448583 (w824431.x + 1) w824431.K P.C₀ P.C₀' w824431.β P.n φ) {V₁ : Val} {E : (P.w261443 k → F) → w654877}
    (v1 : V₁.v364617 P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.w229600 ≤ 2 * (k.e * P.I₁))
    (hE : @w516496 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @w274266 (P.w117315 k w824431 φ) (P.w196953 k) (P.w170518 k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.w951392 k + 1) (P.r k w824431) (P.p k w824431) := by
  obtain ⟨ε₂⟩ := w683829 P.T₂ P.l₂
  have w648164 : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.w951392 k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold v037641.w951392; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, w247127, w187560, -, w850106⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.w076845 P.w636708 P.w706241
    (k.a * P.I₂ + 1) P.γ₂ P.w791396 (v1.mono le_rfl le_rfl (by omega)) h.w674330 (v2 ▸ h.w399631) h.w514551 h.w532452 h.w760360 h.w852352 h.w771264 h.w743392 h.w314678
    h.w891766 le_rfl (lt_of_le_of_lt (by rw [w806200, v2]; gcongr) h.w189132)
  have s1 := w850106 P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.w261443 k) ⟨P.w196953 k, P.w592014, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.w730013 h.w756327 h.w486045 (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.w360849) h.w047207 h.D1 rfl ((w208438 h).v121055 (by omega) (by omega) (by omega))
    h.w915526 h.w165716 h.w025995 h.w710334 _ (@w675393.loc V₁ (@v708981 V₁) _ _ _ _ hE)
  clear w850106
  revert E'
  rw [v2]
  intro E' w247127 w187560 s1
  let _ := P.w117315 k w824431 φ
  have w040329 : card (v188849 (P.T₂ + P.l₂) × P.w261443 k) = P.w482496 k := by simp [v037641.w482496]
  have s2 := w932765 (X := v188849 (P.T₂ + P.l₂) × P.w261443 k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (w040329 ▸ h.w774412) h.w883414 h.w300175
  have w624511 := w687376 (T := P.T) (Q := Fin P.W₀) s2 w247127 h.w744651 (by simp) h.w398654 (by simpa using h.w668428) h.w071046
    (by simpa [v037641.w949636] using h.w934026)
  have w175595 : card (Fin P.W₀ × Fin (P.w730013 false) ⊕ Fin P.w103826 × Fin (P.w730013 true)) = P.w072758 := by simp [v037641.w072758, v037641.w730013]
  have w886459 := w497969 (w196953 := P.w196953 k) (T := P.T) (W := P.W₃) (k := P.w219224)
    (J := Fin P.W₀ × Fin (P.w730013 false) ⊕ Fin P.w103826 × Fin (P.w730013 true))
    (c := P.c + (P.w743629 k + (P.p₂ k).S) * 2 ^ P.T) w187560 h.w109557 h.d1 h.d2
    (fun i hi => (Val.w117944 i.zero_le (by omega)).mono Val.w394778)
    (le_trans (by gcongr; omega) h.d3) (w175595 ▸ h.w485701) ((w208438 h).v121055 (by omega) (by omega) (by omega)) (w175595 ▸ h.w531433)
  rw [w040329, Fintype.card_fin] at w624511
  rw [w175595] at w886459
  have w407511 : v930451 (P.w196953 k) (P.i₁ k + j * P.k₁ k) (P.c + P.w743629 k * 2 ^ P.T) (P.p₂ k + P.p₃) (w174206 (J := P.w464435) E) _ :=
    ((v930451.v376620 (w350669 E)).trans ((((w624511.mono (q := P.p₂ k) h.w586567 rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((w886459.both fun _ => w849728.v777704 _).mono (q := P.p₃) (by simp [v037641.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have w215507 : v930451 (P.w196953 k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.w170518 k ε ψ cn).v382616 (w174206 E)) _ :=
    (v930451.v376620 (w537033 (P.w170518 k ε ψ cn) _)).trans (w407511.both fun _ => w849728.v777704 _)
  have w694113 : (P.pre k).f670928 = P.k₁ k := Nat.zero_add _
  have := w307489 (h := P.h) (i₂ := P.w951392 k + 1) (r := P.r k w824431) w215507 (fun x => (w849728.v777704 _).mul ((w849728.v777704 _).mul
    (w849728.v227210 fun _ => w849728.v227210 fun _ => w849728.v777704 _))) (by omega) fun i a b =>
    w081356 h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, w040329]; rfl) i a b
  rwa [w694113] at this

end
end w357961.v810778
