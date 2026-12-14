import P.M49271
import P.M68225

noncomputable section
namespace w439130.w906888.w487073.w451509
open w351061 NumberField Height MvPolynomial Module w439130.V
open w439130.V.w618655 (w767388 Lift v992012 v732650)

namespace w803928
open w439130.V.w618655.w798481.w134627

theorem w266498 {G G' : ℕ → ℕ} (hT : w249830) (hL : Lift G G') (g : ℕ) (F : Type) [Field F]
    [NumberField F] : 2 * v088870 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ) ≤ v088870 (G' g) F := by
  obtain ⟨-, hmono, w547274, -, hmul⟩ := hT F
  have hG := hL.1
  set y := G (G g) with hy
  have h1 : G (2 ^ g) ≤ y := hG.1 (w390778 hG g)
  have h3 : 3 * g ≤ G g := le_trans (by nlinarith) (w914967 hG g)
  have h2 : G (3 * g) ≤ y := hG.1 h3
  have w159705 : 4 ≤ y := le_trans (by nlinarith) (w914967 hG (G g))
  have h4 : 4 * y ≤ G' g :=
    calc 4 * y ≤ y * y := Nat.mul_le_mul_right _ w159705
      _ ≤ G y := le_trans (by nlinarith) (w914967 hG y)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := w220548 hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  have hA : v088870 (G (2 ^ g)) F ≤ v088870 y F := hmono _ _ h1
  have hB : (G (3 * g) : ℝ) ≤ v088870 y F := (Nat.cast_le.2 h2).trans (w547274 y)
  have hC : ((4 : ℕ) : ℝ) * v088870 y F ≤ v088870 (4 * y) F := hmul y 4
  have hD : v088870 (4 * y) F ≤ v088870 (G' g) F := hmono _ _ h4
  push_cast at hC
  linarith

end w803928

open w439130.V.w618655.w798481.w134627 w803928 in
theorem w422456 : w803928 := by
  intro hT G G' hL w092569 w214339 g n N Φ hN hhom w700477 w523213 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (w523213 (fun _ => 1) (by simp)) none)
  have w762611 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans w700477.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have w197245 : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have w740289 : w313156.v721114 β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (w004514 β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (w700477.1.trans hg2.le),
      fun α => (w775949 _ α).trans ((w556769 e Φ).trans w700477.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have w579418 : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have w557112 : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (w197245 none).trans_ne hx0
  have hv1 : ∀ s t, v761929 w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have w291978 : ∀ s (i : Unit), ∑ l, v761929 w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [v761929, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [w197245, w197245, ← hc]
    simp only [w]
    field_simp
    ring
  rcases w214339 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => w740289) F x' (v761929 w)
    ⟨w579418, w557112, hv1, w291978⟩ with ⟨H, w152520, ⟨⟨k, hk⟩, w795580, hcoeff⟩, w708344⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := w986450 hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), w152520, (w004514 _ H k).1 hk,
      ⟨w795580.trans (h1.trans (hL.2 g)), ?_⟩, w708344⟩
    calc w681076 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := w010845 H w795580 hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨w046266 j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => v761929 w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => v761929 w s (w046266 j t)).det
        rw [w197245, w432209]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => v761929 w s (.inl t)).det
        rw [map_neg, w197245, w402217, ← hc, mul_one]
    have w318921 : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ v992012 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, w954167 _ (w903527 e w700477)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, w480969 (w954167 _ (w903527 e w700477))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := w523213 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have w694793 := w092569 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f w318921 hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at w694793
    have w610328 := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => v761929 w s (I.1 t)).det
    have w150941 : ∀ b, w313156.w485692 β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have w703883 : ∑ s : Fin n, w313156.w485692 β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => w150941 _
        _ = n * logHeight x' := by simp
    have w182475 : ∑ b : Unit, w313156.w485692 β x' b ≤ logHeight x' := by simpa using w150941 ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have w812624 : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, w313156.w485692 β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left w182475 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have w815254 : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    have w137697 : logHeight x' ≤ (finrank ℚ F : ℝ) * (2 * v088870 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ)) := by
      linarith
    have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc logHeight x ≤ logHeight x' := hx'
      _ ≤ _ := w137697
      _ ≤ finrank ℚ F * v088870 (G' g) F := mul_le_mul_of_nonneg_left (w266498 hT hL g F) hd

end w439130.w906888.w487073.w451509
