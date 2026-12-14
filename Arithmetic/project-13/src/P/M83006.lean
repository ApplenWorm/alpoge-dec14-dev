module

public import P.M93163
public import P.M14223
public import P.M28635

@[expose] public section

namespace w357961.v810778.w830823
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma w993845 (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, w843220 (y · c i)) (hd : ∀ i, w843220 (ad · i)) :
    ∃ Θ : (v188849 T → ι → F) → w654877, w851932 (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, w733006 (y (x g) c) ≤ m) →
        Θ x = v668546 H D vr fun g c => w733006 (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : v188849 T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, v844016 vr n j < 2 ^ w := fun n hn j =>
    (w126375 vr hn j).trans_lt (by simpa using hm)
  let off := v844016 vr fun (_ : v188849 T) _ => D
  have w903181 := w410582 (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).w876644 Sum.inl) fun _ _ => w843220.v910903 _
  have w643579 := w923188 (T := T) (w624417 fun j : Fin (r + 1) =>
    w918325 (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => w843220.v910903 _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := w130092 (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => w843220.v910903 _)
    (fun i => (hd i).w876644 Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, v708981.mono (w256543 (w203413 w903181 (w203413 w643579 hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => w733006 (y (x g) c)
  let b₀ : v188849 T → B → F := fun _ p => w687516 w (v844016 vr n p.1) p.2
  have hb : ∀ g j, w733006 (fun i => b₀ g (j, i)) = v844016 vr n j := fun g j => w042790 (small n hy j)
  have w615748 : ∀ b : v188849 T → B → F, (∀ j g, w733006 (fun i => b g (j, i)) = v844016 vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (w348184 (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (w279204 (w615748 b))).trans ((w967944 _ _).trans ?_)
  simp only [hb, forall_const]
  change v777704 (w875043 H D vr n) * _ = ((v668546 H D vr n : ℤ) : w654877)
  rw [v668546]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [w147641 hw, one_mul, e _ (v844016 vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [w689352 hw]

structure w331486 (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  w888633 : ∀ c, w646382 1 fun x => (sg c x : w654877)
  w381210 : ∀ c k, w646382 1 fun x : R ⊕ Unit → F => v777704 (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  w280887 : ∀ c x, w733006 (nb c x) ≤ m

lemma w158601 (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : w331486 C R (r + 1) v m) (arg : C → R → v188849 T × ι) (ad : Fin T → ι) :
    ∃ Θ : (v188849 T → ι → F) → w654877, w851932 (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          v668546 H D K.var fun g c => w733006 (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : w654877) := by
  have w968328 := w599661 (w613196 fun c => w609473 (K.w888633 c).lift (arg c))
  have w427422 := w404949 (w624417 fun p : C × Fin v => w609473 (κ := v188849 T × (ι ⊕ C × Fin v))
    (K.w381210 p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := w993845 (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => w843220.v910903 _) fun _ => w843220.v910903 _
  refine ⟨_, v708981.mono (w203413 w968328 (w256543 (w203413 w427422 hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : v188849 T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have w615748 : ∀ b : v188849 T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (w279204 (w615748 b))).trans ((w967944 _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.w280887 c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def w331486.v663963 {C' : Type} (K : w331486 C R r v m) (f : C' → C) : w331486 C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.w888633 _, fun _ => K.w381210 _,
    fun _ => K.w280887 _⟩

omit [Val] in
theorem w897400 {V : Val} {s α : ℕ} {I : Type} {Φ : I → (v188849 T → ι → F) → w654877} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : w331486 (@w107230 V) (@w574571 V) (r + 1) v m) (hK : ∀ f x, @w107230.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((w733006 (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @w379299 V _ _ _ s α Φ) : ∃ Ψ : I → (v188849 T → ι → F) → ℤ,
      @w379299 Val.v509967 _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : w654877)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * w403448 H (r + 1) (w555256 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.v509967
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨w223361, w755122, e⟩ := w158601 hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.v663963 rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (v188849 T → ι → F) → (v188849 T → A → F) → v188849 T → C → @w574571 V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    v668546 H D (fun c => K.var (rel c)) fun g c => w733006 (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      v708981.mono (w256543 w755122) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have w118672 : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [w118672, w331486.v663963]
  · rw [← hΦ, hΘ, mul_sum, w403448, w009241, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (w628720 hH _ _ _).symm

end
end w357961.v810778.w830823
