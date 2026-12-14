module
public import P.M30483
public import P.M05796
public import P.M52273
public import P.M11483
public import P.M89921
public import P.M61665
public import P.M27890
public import P.M42796
public import P.M47972
public import P.M58996

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L}

private theorem w959795 {G : ℝ} (w110546 : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.w809109 * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans w110546 w.w284840)) (by linarith)

private theorem w644847 {G : ℝ} (w110546 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.w809109 * (√G + 1) ≤ 3000 * w.w809109 * G := by
  have w628739 : 0 ≤ w.w809109 := le_trans (by norm_num) (le_trans w110546 w.w284840)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb w628739
  linarith

private theorem w321048 {G : ℝ} (w110546 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.w809109 * G := by
  have w336675 : 1 ≤ w.w809109 := le_trans w110546 w.w284840
  nlinarith

theorem w178017.w514595.w511651 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    (hc : w.w809109 ≤ sc.T) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (w568087 : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * w154501 (w.v072991 β) (w568087 c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.w425505 β X (w568087 ∘ Z)) ⊞₂ w851296 w.W Z) (J.Y X ⊞₂ w851296 w.W Z) ≤ 50 * sc.e := by
  have hω : w.w231743 sc.ω := J.w131364
  have hX' : w369767 (w.w425505 β X (w568087 ∘ Z)) :=
    (Indep.w381272 hX hXZ fun c => Equiv.addRight (w909024 (w.v072991 β) q (w568087 c))).1
  have hτ : 0 < sc.τ := sc.w282656
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.v040221 P (J.Y (w.w425505 β X (w568087 ∘ Z))) ⊞₂ w.v040221 P (w851296 w.W Z))
        (w.v040221 P (J.Y X) ⊞₂ w.v040221 P (w851296 w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.w953472 sc.e _ := J.names X hX
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.w467740 := hω hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    obtain ⟨E, w904687, w478534, hE, w745764⟩ := w467527 w hX hXZ w568087 hκ hSp sc.n
    have w125084 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w190203]
      push_cast
      have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      have w948063 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) w773064) w110546
      linarith only [w773064, J.hat, w948063]
    have w515585 : w.w625872 P sc.n sc.τ E (fun o => w136914 (w.v072991 β) (X o)) := ⟨w904687, by linarith⟩
    have w074268 : w.w625872 P sc.n sc.τ (fun o => E o + w.w293067 P sc.n (w568087 (Z o)))
        (fun o => w136914 (w.v072991 β) (w.w425505 β X (w568087 ∘ Z) o)) := by
      refine ⟨(Indep.w381272 w904687 w478534 fun c => Equiv.addRight (w.w293067 P sc.n (w568087 c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ w074268
    have d₂ := h₂ _ w515585
    have hcone : w.v886128.v439092 P sc.n a (fun o => E o + w.w293067 P sc.n (w568087 (Z o))) ⊞₂
        w851296 (w.A.res P) Z = w.v886128.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) Z := by
      simp only [w883580.w178017.v439092, dif_pos h7]
      simp only [w178017.v886128]
      rw [← (w.core P).w740514 w512847]
      erw [← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have := w883580.Cone.w465249 (w.sys P h7) (fun c => w.w293067 P sc.n (w568087 c)) J.w321324
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) w904687 w478534
      simpa only [one_smul] using this
    rw [w.w936106 hSp w512847]
    calc dist (w.v040221 P (J.Y (w.w425505 β X (w568087 ∘ Z))) ⊞₂ w851296 (w.A.res P) Z) (w.v040221 P (J.Y X) ⊞₂ w851296 (w.A.res P) Z)
        ≤ dist (w.v040221 P (J.Y (w.w425505 β X (w568087 ∘ Z))) ⊞₂ w851296 (w.A.res P) Z)
            (w.v886128.v439092 P sc.n a (fun o => E o + w.w293067 P sc.n (w568087 (Z o))) ⊞₂ w851296 (w.A.res P) Z) +
          dist (w.v886128.v439092 P sc.n a (fun o => E o + w.w293067 P sc.n (w568087 (Z o))) ⊞₂ w851296 (w.A.res P) Z)
            (w.v040221 P (J.Y X) ⊞₂ w851296 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (w933315 _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have hF0 : (w851296 w.W Z).v463997 = 0 := (w.W.w292090 (w437213 w512847)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := w443747 w w512847 hsq he he1 (by rw [w922682]; exact hH)
  rw [w922682] at hFa
  have key := w.w560566 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (w959795 w w110546 hsq) (w644847 w w110546 hG) w892596
  linarith

theorem w178017.w514595.w688120 {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    (hc : w.w809109 ≤ sc.T) (J' : w.w514595 sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : w131897 → w778835 w.D q}
    {Y' : w131897 → w778835 w.D q'} (hXY : w369767 (v908891 X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.w425505 β X (w.w623945 β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.w231743 sc.ω := J.w131364
  obtain ⟨hX, hY, w001648⟩ := w250976.1 hXY
  have hX' : w369767 (w.w425505 β X (w.w623945 β Y')) :=
    (Indep.w381272 hX w001648 fun c => Equiv.addRight (w909024 (w.v072991 β) q (w136914 (w.v072991 β) c))).1
  have hτ : 0 < sc.τ := sc.w282656
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w363424 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.v040221 P (J.Y (w.w425505 β X (w.w623945 β Y'))) ⊞₂ w.v040221 P (J'.Y Y'))
        (w.v040221 P (J.Y X) ⊞₂ w.v040221 P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.w953472 sc.e _ := J.names X hX
    have n₃ : sc.ω.w953472 sc.e _ := J'.names Y' hY
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.w467740 := hω hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
    have w948063 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) w773064) w110546
    obtain ⟨E, w614549, w004449, hE, w676859, hsum⟩ := w256455 w (β := β) hXY hSp sc.n
    obtain ⟨w904687, w532379, w952469⟩ := w250976.1 w004449
    have w125084 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w190203]; push_cast; linarith only [w773064, J.hat, w948063]
    have w091341 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w363424]; push_cast; linarith only [w773064, J'.hat, w948063]
    have w985840 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ w190203]; linarith
    have d₁ := h₁ (fun o => E o + w614549 o)
      ⟨(Indep.w381272 w532379 w952469.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨w904687, by linarith⟩
    have d₃ := h₃ w614549 ⟨w532379, by linarith⟩
    have hcone : w.v886128.v439092 P sc.n a (fun o => E o + w614549 o) ⊞₂ w.v886128.v439092 P sc.n a' w614549 =
        w.v886128.v439092 P sc.n a E ⊞₂ w.v886128.v439092 P sc.n a' w614549 := by
      simp only [w883580.w178017.v439092, dif_pos h7]
      simp only [w178017.v886128]
      erw [← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have := w883580.Cone.w356145 (w.sys P h7) J.w321324 J'.w321324 0 (fun m μ _ => by simpa using ha m μ) 1 1 w004449
      simpa using this
    calc dist (w.v040221 P (J.Y (w.w425505 β X (w.w623945 β Y'))) ⊞₂ w.v040221 P (J'.Y Y'))
          (w.v040221 P (J.Y X) ⊞₂ w.v040221 P (J'.Y Y'))
        ≤ dist (w.v040221 P (J.Y (w.w425505 β X (w.w623945 β Y'))) ⊞₂ w.v040221 P (J'.Y Y'))
            (w.v886128.v439092 P sc.n a (fun o => E o + w614549 o) ⊞₂ w.v886128.v439092 P sc.n a' w614549) +
          dist (w.v886128.v439092 P sc.n a (fun o => E o + w614549 o) ⊞₂ w.v886128.v439092 P sc.n a' w614549)
            (w.v040221 P (J.Y X) ⊞₂ w.v040221 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (w933315 _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (w933315 _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have w415612 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.w560566 sc hω hc (J.approx _ hX') (J.approx X hX) (J'.w252960 Y' hY).v463997
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (w321048 w w110546 hG) w892596
  linarith

theorem w178017.w514595.w703757 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    (hc : w.w809109 ≤ sc.T) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (w568087 : Δ → 𝓞 L) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * w154501 (w.v072991 β) (w568087 c) ≤ τ₀ * q) :
    dist (J.Y (w.w425505 β X (w568087 ∘ Z)) ⊞₂ w851296 w.W Z) (J.Y X ⊞₂ w851296 w.W Z) ≤
      50 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.w231743 sc.ω := J.w131364
  have hX' : w369767 (w.w425505 β X (w568087 ∘ Z)) :=
    (Indep.w381272 hX hXZ fun c => Equiv.addRight (w909024 (w.v072991 β) q (w568087 c))).1
  have hτ : 0 < sc.τ := sc.w282656
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hT : 100 ≤ sc.T := sc.w487912
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.w840497]
  have w012677 : 0 ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := w178017.w514595.w847700 w J hX'
    have hn₂ := w178017.w514595.w847700 w J hX
    have hd : dist (J.Y (w.w425505 β X (w568087 ∘ Z)) ⊞₂ w851296 w.W Z) (J.Y X ⊞₂ w851296 w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (w933315 _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change w225675 _ + w225675 _ ≤ _
      linarith
    have w316566 : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have w427748 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) w316566
    have hs : √(sc.T / 4) ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [w427748, hε, hT])
    have w122819 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have w941848 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.v040221 P (J.Y (w.w425505 β X (w568087 ∘ Z))) ⊞₂ w.v040221 P (w851296 w.W Z))
        (w.v040221 P (J.Y X) ⊞₂ w.v040221 P (w851296 w.W Z)) ≤
          2 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.w953472 sc.e _ := J.names X hX
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.w467740 := hω hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    obtain ⟨E, w904687, w478534, hE, w745764⟩ := w467527 w hX hXZ w568087 hκ hSp sc.n
    obtain ⟨E'', w005286⟩ := w.w104564 hSp (n := sc.n) hX'
    have w125084 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w190203]; push_cast
      have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      have w948063 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) w773064) w110546
      linarith only [w773064, J.hat, w948063]
    have w710847 : τ₀ * q / q = τ₀ := by field_simp
    rw [w710847] at w745764
    have w783851 : w369767 (fun o => E o + w.w293067 P sc.n (w568087 (Z o))) :=
      (Indep.w381272 w904687 w478534 fun c => Equiv.addRight (w.w293067 P sc.n (w568087 c))).1
    have d₁ := h₁ E'' ⟨w005286.1, by linarith [w005286.2]⟩
    have d₂ := h₂ E ⟨w904687, by linarith⟩
    have hcone : w.v886128.v439092 P sc.n a (fun o => E o + w.w293067 P sc.n (w568087 (Z o))) ⊞₂
        w851296 (w.A.res P) Z = w.v886128.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) Z := by
      simp only [w883580.w178017.v439092, dif_pos h7]
      simp only [w178017.v886128]
      rw [← (w.core P).w740514 w512847]
      erw [← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have := w883580.Cone.w465249 (w.sys P h7) (fun c => w.w293067 P sc.n (w568087 c)) J.w321324
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) w904687 w478534
      simpa only [one_smul] using this
    have hp : v780494 (fun o => E'' o - (E o + w.w293067 P sc.n (w568087 (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := v724198.w814336 (fun o => E o + w.w293067 P sc.n (w568087 (Z o)) ≠
        w.w293067 P sc.n (w.w623945 β (w.w425505 β X (w568087 ∘ Z)) o))
      have : v780494 (fun o => E'' o - (E o + w.w293067 P sc.n (w568087 (Z o))) ≠ 0) ≤
          v780494 (fun o => E'' o ≠ w.w293067 P sc.n (w.w623945 β (w.w425505 β X (w568087 ∘ Z)) o)) +
            v780494 (fun o => E o + w.w293067 P sc.n (w568087 (Z o)) ≠ w.w293067 P sc.n (w.w623945 β (w.w425505 β X (w568087 ∘ Z)) o)) :=
        v724198.w268309 (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [w005286.2]
    have w434381 : v780494 (fun o => E'' o ≠ w.w293067 P sc.n (w.w623945 β (w.w425505 β X (w568087 ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := w005286.2
    have w496657 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have w011886 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) w768970
      have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.w746105, mul_le_mul_of_nonneg_left w011886 w143865]
    have w132612 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.w293067 P sc.n (w568087 (Z o)))) ≤
        Real.binEntropy (v780494 fun o => E'' o - (E o + w.w293067 P sc.n (w568087 (Z o))) ≠ 0) +
          (v780494 fun o => E'' o - (E o + w.w293067 P sc.n (w568087 (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      w304879 (v724198.w863886 w005286.1.1 w783851.1 (fun a b => a - b)) 0
    have hp0 := v724198.w814336 (fun o => E'' o - (E o + w.w293067 P sc.n (w568087 (Z o))) ≠ 0)
    have w427748 : Real.binEntropy (v780494 fun o => E'' o - (E o + w.w293067 P sc.n (w568087 (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp w496657 w132612 (by linarith)
    have w245098 : dist (w.v886128.v439092 P sc.n a E'')
        (w.v886128.v439092 P sc.n a (fun o => E o + w.w293067 P sc.n (w568087 (Z o)))) ≤
        4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [w883580.w178017.v439092, dif_pos h7]
      simp only [w178017.v886128]
      erw [(w.core P).w188693.dist_eq]
      refine le_trans (w883580.Cone.w575372 (w.sys P h7) J.w321324 (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        w005286.1 w783851) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.w936106 hSp w512847]
    calc dist (w.v040221 P (J.Y (w.w425505 β X (w568087 ∘ Z))) ⊞₂ w851296 (w.A.res P) Z) (w.v040221 P (J.Y X) ⊞₂ w851296 (w.A.res P) Z)
        ≤ dist (w.v040221 P (J.Y (w.w425505 β X (w568087 ∘ Z))) ⊞₂ w851296 (w.A.res P) Z)
            (w.v886128.v439092 P sc.n a E'' ⊞₂ w851296 (w.A.res P) Z) +
          dist (w.v886128.v439092 P sc.n a E'' ⊞₂ w851296 (w.A.res P) Z)
            (w.v886128.v439092 P sc.n a (fun o => E o + w.w293067 P sc.n (w568087 (Z o))) ⊞₂ w851296 (w.A.res P) Z) +
          dist (w.v886128.v439092 P sc.n a (fun o => E o + w.w293067 P sc.n (w568087 (Z o))) ⊞₂ w851296 (w.A.res P) Z)
            (w.v040221 P (J.Y X) ⊞₂ w851296 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (w933315 _ _ _ _) ?_) (le_trans (w933315 _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add w245098 le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have hF0 : (w851296 w.W Z).v463997 = 0 := (w.W.w292090 (w437213 w512847)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := w443747 w w512847 hsq he he1 (by rw [w922682]; exact hH)
  rw [w922682] at hFa
  have key := w.w560566 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (w959795 w w110546 hsq) (w644847 w w110546 hG) w892596
  linarith

end w883580.Field.v690086
