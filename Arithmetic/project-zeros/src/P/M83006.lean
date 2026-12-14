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
  classical
  have : Nonempty (ι ⊕ Fin (r + 1) × Fin w) := ⟨.inr (0, ⟨0, hw⟩)⟩
  have hy' : ∀ c i, w843220 fun z : ι ⊕ Fin (r + 1) × Fin w → F => y (fun i => z (.inl i)) c i :=
    fun c i => (hy c i).w876644 _
  have ho : ∀ j k, w843220 fun z : ι ⊕ Fin (r + 1) × Fin w → F => z (.inr (j, k)) := fun j k => Comp.w843220.v910903 _
  have hd' : ∀ i, w843220 fun z : ι ⊕ Fin (r + 1) × Fin w → F => ad (fun i => z (.inl i)) i :=
    fun i => (hd i).w876644 _
  have hB : card (v188849 T) = 2 ^ T := by simp [v188849]
  have hoff : ∀ j, v844016 vr (fun (_ : v188849 T) _ => D) j ≤ 2 ^ T * (card C * m) := fun j => by
    simpa [hB] using w126375 vr (n := fun (_ : v188849 T) (_ : C) => D) (fun _ _ => hD) j
  obtain ⟨w208319, h3, w694113⟩ := w130092 (T := T) (fun k => ho (Fin.last r) k) hd' h₀
    (off := v844016 vr (fun (_ : v188849 T) _ => D) (Fin.last r)) ((hoff _).trans_lt hm)
  have h1 := w410582 (T := T) vr hy' ho
  have h2 := w923188 (T := T) (w624417 fun j => w918325 (fun k => ho j k) (H 0)
    (v844016 vr (fun (_ : v188849 T) _ => D) j) (H j))
  refine ⟨_, w322627 (w256543 (w203413 (w203413 h1 h2) h3)) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have a1 : (r + 1) * (10 * w + 2) + (r + 1) * w ≤ 12 * ((r + 1) * (T + r + 5) * (w + 1)) := by
      have : w + 1 ≤ (T + r + 5) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have a2 : T + w + 1 ≤ (r + 1) * (T + r + 5) * (w + 1) := by
      have : T + w + 1 ≤ (T + r + 5) * (w + 1) := by nlinarith
      rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : (r + 1) * (T + (r + 1) + 4) = (r + 1) * (T + r + 5) := by ring
    rw [a3]
    nlinarith
  · intro x hx hxm
    set n : v188849 T → C → ℕ := fun g c => w733006 (y (x g) c) with hn
    have hN : ∀ j, v844016 vr n j < 2 ^ w := fun j => by
      have := w126375 vr (n := n) (fun g c => hxm g c) j
      rw [hB] at this; omega
    let w277002 : v188849 T → Fin (r + 1) × Fin w → F := fun _ q => w687516 w (v844016 vr n q.1) q.2
    have w055743 : ∀ g j, w733006 (fun k => w277002 g (j, k)) = v844016 vr n j := fun g j => w042790 (hN j)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single w277002 (fun b _ hb => ?_) (by simp)]
    · rw [w147641 (fun j g => by rw [w055743 g]; rfl), one_mul]
      by_cases hW : w875043 H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH] at hl
        rw [w147641 (fun g j => by rw [w055743 g]; exact hW j), one_mul,
          w694113 _ (v844016 vr n (Fin.last r)) (fun g => hx g) (fun g => w055743 g _) (by omega) (by rw [h0] at hl; omega)]
        simp [v668546, hW]
      · rw [w689352 (fun h => hW fun j => by simpa [w055743] using h 0 j), zero_mul]
        simp [v668546, hW]
    · rw [w689352, zero_mul, zero_mul]
      intro hP
      apply hb
      funext g q
      exact congrFun (w323031 ((hP q.1 g).trans (w055743 g q.1).symm)) q.2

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
  classical
  have hy : ∀ c i, w843220 fun z : ι ⊕ C × Fin v → F => z (.inr (c, i)) := fun c i => Comp.w843220.v910903 _
  have hd : ∀ i, w843220 fun z : ι ⊕ C × Fin v → F => z (.inl (ad i)) := fun i => Comp.w843220.v910903 _
  obtain ⟨w200680, w378224, em⟩ := w993845 (T := T) (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var
    (y := fun z c i => z (.inr (c, i))) (ad := fun z i => z (.inl (ad i))) hy hd
  have hc : w516496 (card C * (card (Fin v) * 1)) fun q : v188849 T × (ι ⊕ C × Fin v) → F =>
      v777704 (∀ c k, q (0, .inr (c, k)) = K.nb c (fun t => q ((arg c t).1, .inl (arg c t).2)) k) :=
    w624417 fun c => w624417 fun k => w987486 (w609473 (w516496.lift (K.w381210 c k))
      (Sum.elim (fun t => ((arg c t).1, Sum.inl (arg c t).2)) fun _ => (0, Sum.inr (c, k)))) fun q => rfl
  have hs : w516496 (card C * 1) fun q : v188849 T × ι → F => ∏ c, ((K.sg c fun t => q (arg c t) : SignType) : w654877) :=
    w613196 fun c => w609473 (w516496.lift (K.w888633 c)) (arg c)
  refine ⟨_, w322627 (w203413 (w599661 hs) (w256543 (w203413 (w404949 hc) w378224))) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
    generalize (r + 1) * (T + r + 5) * (w + 1) = X
    generalize card C = a
    ring_nf; omega
  · intro x hx
    let w277002 : v188849 T → C × Fin v → F := fun g q => K.nb q.1 (fun t => x (g + (arg q.1 t).1) (arg q.1 t).2) q.2
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    rw [Finset.sum_eq_single w277002 (fun b _ hb => ?_) (by simp)]
    · rw [w147641 (fun g c k => rfl), one_mul, em _ (fun g => funext fun i => hx g i)
        (fun g c => K.w280887 c fun t => x (g + (arg c t).1) (arg c t).2)]
      push_cast
      rfl
    · rw [w689352, zero_mul]
      intro hP
      exact hb (funext fun g => funext fun q => hP g q.1 q.2)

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
  classical
  obtain ⟨E, _, Θ, d, hE, ⟨A, w915899, _, _, arg, rel, hA, w177481, hΘ⟩, hd⟩ := h
  have w618577 : 2 ^ T * (card w915899 * m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ w177481)) hm
  obtain ⟨w488168, w923935, w368920⟩ := @w158601 Val.v509967 (((E ⊕ Fin T) ⊕ ι) ⊕ A) w915899 (@w574571 V) _ T r v w m D h₀ H hH h0 hw w618577 hD
    (K.v663963 rel) (fun c t => ((arg c t).1, Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
      fun j => .inl (.inr j)) .inr (arg c t).2)) (fun j => .inl (.inl (.inr j)))
  refine ⟨fun i x => ∑ u : v188849 T → A → F, (∏ g, ∏ c, (K.sg (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2 : ℤ)) *
      v668546 H D (fun c => K.var (rel c)) fun g c => w733006 (K.nb (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2),
    ⟨E ⊕ Fin T, inferInstance, fun z => ∑ u : v188849 T → A → F, w488168 fun g => Sum.elim (z g) (u g),
      fun i g => Sum.elim (d i g) g, ?_, @w322627 Val.v509967 _ _ _ _ _ _ (@w256543 Val.v509967 _ _ _ A _ _ w923935) ?_
      fun _ => rfl, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have := Nat.mul_le_mul_right (v + 1) w177481
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro i x
    have key : ∀ g u (p : (E ⊕ ι) ⊕ A), Sum.elim (Sum.elim (Sum.elim (d i g) g) (x g)) u
        (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) fun j => .inl (.inr j)) .inr p) =
        Sum.elim (Sum.elim (d i g) (x g)) u p := by
      rintro g u ((a | a) | a) <;> rfl
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [w368920 _ fun g j => rfl]
    simp only [key, w331486.v663963]
    push_cast
    rfl
  · intro i x
    rw [← hd i x, hΘ]
    simp only [hK]
    rw [Finset.mul_sum, w403448, w009241, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← w403448, w628720 hH (fun c => K.var (rel c))]
    push_cast
    rfl

end
end w357961.v810778.w830823
