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
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : w016332} {w824431 : w142268} {P : v037641}

private lemma w071613 (j : ℕ) : (P.w196953 k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.w741821 else if j < P.w951392 k then P.w592014 else P.h := rfl
private lemma w585861 : 1 ≤ P.i₁ k := by unfold v037641.i₁; omega
private lemma w865720 : P.i₁ k ≤ P.w951392 k := by unfold v037641.w951392; omega

lemma w211561 (h : w478944 k w824431 P) : (P.w196953 k).Flat 1 (1 + k.e * P.I₁) P.w741821 :=
  ⟨le_rfl, by rw [w071613, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [w071613, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma w208438 (h : w478944 k w824431 P) : (P.w196953 k).Flat (P.i₁ k) (P.w951392 k) P.w592014 := by
  have := w585861 (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [w071613, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [w071613, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [w071613, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma w957237 (r) : (P.w196953 k).Flat (P.w951392 k + 1) r P.h := by
  have := w585861 (k := k) (P := P); have := w865720 (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [w071613, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma w926654.w738572 (p : w926654) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma w926654.w193341 (p : w926654) : w926654.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma w926654.w045258 (p : w926654) : (⟨0, 0, 0, 0, 0⟩ + p : w926654).f670928 = p.f670928 := zero_add _

lemma w081356 (h : w478944 k w824431 P) (X : w339253 w824431.x w824431.C w824431.C₂) (Y : v820467 w824431.e' w824431.x w824431.C w824431.C₃) (hK : 0 < w824431.K) {φ}
    (hφ : w448583 (w824431.x + 1) w824431.K P.C₀ P.C₀' w824431.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.w464435 * card (P.w935681 k) + (P.π + (P.w392597 + (P.w816339 * 2 + P.w342685)))) (h2 : card J₂ ≤ P.W₀ + P.w103826)
    (h3 : card Kv ≤ P.w188269 k) (i) (hi : P.w951392 k + 1 ≤ i) (hr : i + (P.w279451 k w824431).f670928 ≤ P.r k w824431) :
    @Box _ _ (P.w117315 k w824431 φ) (P.w196953 k) P.h i (P.w279451 k w824431) _ (both
      (w362597 (T := P.T) (J := J₁) (w613442 := Fin P.T ⊕ Fin P.T) (Kv := v188849 (P.l + 1)))
      (both (w362597 (J := J₂) (w613442 := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (w489190 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.w219224))) (w613442 := Fin (P.w219224 - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.w117315 k w824431 φ
  have env : w038836 (P.w117315 k w824431 φ) (P.w196953 k) w824431.x w824431.C P.T P.h (P.w951392 k + 1) (P.r k w824431) P.v₀ w824431.K P.n :=
    ⟨w957237 _, h.w023185, h.w744651, h.w330657, h.w291764, hK, P.C₀, P.C₀', w824431.β, φ, hφ,
      fun j h1 h2 => (Val.w117944 h1 h2).mono Val.w026539, h.w252284, h.w736149, h.w023526, h.w605161⟩
  have e0 : (P.w698452 w824431 (2 ^ (P.l + 1))).f670928 = 3 * P.v080436 := rfl
  have e1 : (P.w698452 w824431 (P.w188269 k)).f670928 = 3 * P.v080436 := rfl
  have w033666 : (P.w246440 w824431).f670928 = P.lam := rfl
  have e2 : (P.w698452 w824431 (P.w188269 k) + P.w246440 w824431).f670928 = 3 * P.v080436 + P.lam := rfl
  have w694113 : (P.w279451 k w824431).f670928 = 3 * P.v080436 + (3 * P.v080436 + P.lam) := rfl
  have hF := w957237 (k := k) (P := P) (P.r k w824431)
  have w971503 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.v080436 hi (by omega) rfl h.w083317 h.w529538 h.w566908 h.w324637
    h.w320195 J₁ (Fin P.T ⊕ Fin P.T) (v188849 (P.l + 1)) h1 (by simp) (by simp)
  have w643057 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.v080436 + 0)) (P.W₀ + P.w103826) (P.T + P.T) (P.w188269 k) P.v P.v080436 (by omega)
    (by omega) rfl h.w606293 h.w638747 h.w489281 h.w324637 h.w320195 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have w101995 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.v080436 + 0) + (3 * P.v080436 + 0)) P.W₃ P.w219224 P.kt P.z P.lam P.v (by omega)
    (by omega) h.w865680 h.w196100 h.w401455 h.w688768 h.w461860 h.w372952 h.w071323 h.w283371 h.w069990 (Fin P.W₃) (Fin (2 ^ (2 * P.w219224)))
    (Fin (P.w219224 - 2)) (Fin 2) (by simp) (by simp) (by have := h.w930564; simp; omega)
  have w686601 : ∀ {J w613442 Kv : Type} (x : v188849 P.T → J × ((Bool ⊕ w613442) ⊕ Kv) → F), w849728 (w362597 x) := fun _ => w849728.v777704 _
  have w782478 : ∀ x, w849728 (w489190 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.w219224))) (w613442 := Fin (P.w219224 - 2))
    (Kv := Fin 2) x) := fun _ => w849728.v227210 fun _ => w849728.v227210 fun _ => w849728.v777704 _
  exact Box.both w971503 (Box.both w643057 w101995 w686601 w782478 (hF.v121055 (by omega) (by omega) (by omega))) w686601
    (fun x => (w686601 _).mul (w782478 _)) (hF.v121055 hi (by omega) (by omega))

lemma v205952 (h : w478944 k w824431 P) (L : v752461 k.a k.e k.K k.n₀) (X : w339253 w824431.x w824431.C w824431.C₂) (Y : v820467 w824431.e' w824431.x w824431.C w824431.C₃)
    (hK : 0 < w824431.K) {φ} (hφ : w448583 (w824431.x + 1) w824431.K P.C₀ P.C₀' w824431.β P.n φ) {V₁ : Val} {E : (P.w261443 k → F) → w654877}
    (v1 : V₁.v364617 P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.w229600 ≤ 2 * (k.e * P.I₁))
    (hE : @w516496 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @w274266 (P.w117315 k w824431 φ) (P.w196953 k) (P.w170518 k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.w951392 k + 1) (P.r k w824431) (P.p k w824431) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have w599326 : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.w951392 k := by simp only [v037641.w951392, v037641.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := w683829 P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, w076856, w052936, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.w076845 P.w636708 P.w706241
    (k.a * P.I₂ + 1) P.γ₂ P.w791396 (v1.mono le_rfl le_rfl (by omega)) h.w674330 (by rw [v2]; exact h.w399631) h.w514551 h.w532452 h.w760360
    h.w852352 h.w771264 h.w743392 h.w314678 h.w891766 le_rfl (by
      rw [w806200, v2]; have := h.w189132; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.w261443 k)
    ⟨P.w196953 k, P.w592014, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.w730013 h.w756327 h.w486045
    (by rw [v2]; rfl) (by rw [v2]; exact h.w360849) h.w047207 h.D1 rfl
    ((w208438 h).v121055 (by simp only [v037641.i₁]; omega) (by omega) (by omega)) h.w915526 h.w165716 h.w025995 h.w710334
    (fun x => ∏ g, E (x g)) (@w675393.loc V₁ (@v708981 V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' w076856 w052936 hS'
  let e : v188849 (P.T₂ + P.l₂) × P.w261443 k ≃ (P.w261443 k × v188849 P.T₂) × v188849 P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (v188849 (P.T₂ + P.l₂) × P.w261443 k) = P.w482496 k := by simp [v037641.w482496]
  have hN := w932765 (Λ := P.Λ) e (f := fun x : v188849 (P.T₂ + P.l₂) × P.w261443 k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.w774412 b) h.w883414 h.w300175
  let _ : Val := P.w117315 k w824431 φ
  have hR := w687376 (T := P.T) (w103826 := P.w103826) (x := P.x₂) (Q := Fin P.W₀) hN w076856 h.w744651 (by simp) h.w398654
    (by simpa using h.w668428) h.w071046 (by simpa [v037641.w949636] using h.w934026)
  have w043364 := hR.mono (c' := P.c + (P.w743629 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.w586567; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact w926654.w738572 _)
  have w513829 : card (Fin P.W₀ × Fin (P.w730013 false) ⊕ Fin P.w103826 × Fin (P.w730013 true)) = P.w072758 := by simp [v037641.w072758, v037641.w730013]
  have hs : (P.w196953 k).s = P.s := rfl
  have w672386 : (P.p₂ k).cm = 0 := rfl
  have w643367 := w497969 (V := P.w117315 k w824431 φ) (w196953 := P.w196953 k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.w743629 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.w592014) (D₁ := P.D₁) (m := P.w320406 k) (d := P.d) (k := P.w219224) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.w730013 false) ⊕ Fin P.w103826 × Fin (P.w730013 true)) (E := E')
    w052936 h.w109557 h.d1 h.d2 (fun j' hj' => (Val.w117944 (Nat.zero_le _) (by omega)).mono Val.w394778)
    (by
      show card (P.w633492 k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.w219224
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.w951392 k + 1 by omega)
      omega)
    (by rw [w513829]; exact h.w485701) ((w208438 h).v121055 (by simp only [v037641.i₁]; omega) (by omega) (by omega))
    (by have := h.w531433; rw [w513829, hs, w672386]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have w683520 := (w643367.mono le_rfl rfl (q := P.p₃) (by rw [w513829]; exact w926654.w738572 _)).both
    (k := w362597 (T := P.T) (J := Fin P.W₀ ⊕ Fin P.w103826) (w613442 := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.w949636 k) ⊕ (v188849 (P.T₂ + P.l₂) × P.w261443 k))) (fun _ => w849728.v777704 _)
  have w660186 := ((v930451.v376620 (w350669 (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (w043364.trans w683520)).mono
    le_rfl (w926654.w045258 _) (w926654.w193341 _)
  have hP : v930451 (P.w196953 k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (v930451.v376620 (w537033 (P.w170518 k ε ψ cn) (w174206 E))).trans (w660186.both (k := w362597) (fun _ => w849728.v777704 _))
  have hpe : (P.pre k).f670928 = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.w170518 k ε ψ cn).w779882 ≤ card P.w464435 * card (P.w935681 k) + (P.π + (P.w392597 + (P.w816339 * 2 + P.w342685))) := by simp
  have w915672 : card (Fin (P.w949636 k) ⊕ (v188849 (P.T₂ + P.l₂) × P.w261443 k)) ≤ P.w188269 k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := w307489 (h := P.h) (r := P.r k w824431) (i₂ := P.w951392 k + 1) (q := P.w279451 k w824431) hP
    (fun _ => (w849728.v777704 _).mul ((w849728.v777704 _).mul (w849728.v227210 fun _ => w849728.v227210 fun _ => w849728.v777704 _)))
    (by rw [hpe]; omega) (fun i hi hr => w081356 h X Y hK hφ c1 (by simp) w915672 i hi hr)
  rw [hpe] at key
  exact key

end
end w357961.v810778
