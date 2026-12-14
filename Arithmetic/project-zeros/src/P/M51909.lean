module

public import P.M01645
public import P.M24752
public import P.M18455
public import P.M90789
public import P.M50030
public import P.M59184
public import P.M61418
public import P.M88747
public import P.M62551
public import P.M70893
public import P.M26091
public import P.M30227
public import P.M23836
public import P.M10057
public import P.M59482
public import P.M63185
public import P.M57486

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560

section CharP

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem w141426 {F : w131897 → σ → ZMod (p ^ n)} (hF : w369767 F) (α : σ) : w369767 fun ω => F ω α :=
  ((w834876 (E := fun α ω => F ω α)).1 hF).1 α

private theorem w279850 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α))
    (hB : ∀ α, w849085 n (B α)) (hle : ∀ α m μ, A α m μ ≤ B α m μ) {F : w131897 → σ → ZMod (p ^ n)}
    (hF : w369767 F) {Γ : Type} {V : w131897 → Γ} (hV : Loc V) :
    w530770 (v896483 S n A F) (w851296 W V) ≤ w530770 (v896483 S n B F) (w851296 W V) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ α m μ, B α m μ ≤ ρ := by
    choose b hb using fun α => (hB α).2.1
    exact ⟨∑ α, b α, fun α m μ =>
      (hb α m μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  obtain ⟨I₁, hI₁⟩ := hF.1
  obtain ⟨I₂, hI₂⟩ := hV
  have w786843 : DependsOn (v908891 F V) ((I₁ ∪ I₂ : Finset v642603) : Set v642603) :=
    w063112.w020749 hI₁ hI₂
  obtain ⟨C, J, w213934, hC, w413845⟩ := w945056 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have w839042 : DependsOn C (J : Set v642603) := w063112.w963161 w413845
  have w801168 : Indep C (v908891 F V) := w188743 w839042 w786843 w213934.symm
  have hCF : Indep C F :=
    w801168.mono (w063112.w656511 C) (w063112.w918754 F V)
  have w634210 : Indep C V :=
    w801168.mono (w063112.w656511 C) (w063112.w240671 F V)
  have w220906 : w369767 (v908891 C F) := w250976.2 ⟨hC, hF, hCF⟩
  obtain ⟨G, w281082⟩ : ∃ G : w131897 → σ → ZMod (p ^ n), G = fun ω => F ω - C ω := ⟨_, rfl⟩
  have w094850 : w369767 (v908891 G C) := by
    have h := w369767.w153800 w220906.swap (fun c => -c)
    rw [w281082]
    simpa only [sub_eq_add_neg] using h
  have w868705 : w369767 (v908891 C G) := w094850.swap
  have hG : w369767 G := w094850.v206528
  have w350035 : Indep G C := w094850.v255836
  have w619831 : Indep F C := hCF.symm
  have w748502 : (fun ω => G ω + C ω) = F := by
    funext ω
    rw [w281082]
    exact sub_add_cancel (F ω) (C ω)
  have w885618 : (fun ω => C ω + G ω) = F := by
    funext ω
    rw [w281082]
    exact add_sub_cancel (C ω) (F ω)
  have w631487 := w339247 S hA
  have hNB := w339247 S hB
  have w553639 : w521195 (v896483 S n B G) := hNB.w252960 G hG
  have w983368 : v050344 G (v896483 S n B G) := w320221 S hB hG
  have w320259 : w521195 (v896483 S n B F) := hNB.w252960 F hF
  have w738926 : v050344 F (v896483 S n B F) := w320221 S hB hF
  have w737560 : v050344 V (w851296 W V) := w866599 ⟨I₂, hI₂⟩
  have w415848 : w521195 (v896483 S n A C) := w631487.w252960 C hC
  have hfC : v050344 C (v896483 S n A C) := w320221 S hA hC
  have w807590 : v050344 C (ρ • w851296 W C) := w181844.w979112 (w866599 hC.1) ρ
  have hpos : 0 ≤ w530770 (v896483 S n B G) (w851296 W V) := by
    rw [w903466.w044525]
    show 0 ≤ w530770 (w851296 W V) (w381257 Finset.univ fun α => w255659 S n (B α) fun ω => G ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (w667358 (w851296 W V) Finset.univ _)
    rw [w903466.w044525]
    exact w086207 S (hB α) (w141426 hG α) (w737560.w982659 ⟨I₂, hI₂⟩)
  have h1 : w530770 (v896483 S n A F) (w851296 W V) ≤ w530770 (v896483 S n A F ⊞₂ v896483 S n B G) (w851296 W V) := by
    have hb := w903466.w828581 (w851296 W V) (v896483 S n A F) (v896483 S n B G)
    rw [w903466.w044525 (w851296 W V) (v896483 S n A F), w903466.w044525 (w851296 W V) (v896483 S n B G),
      w903466.w044525 (w851296 W V)] at hb
    linarith
  have h2 : v896483 S n A F ⊞₂ v896483 S n B G = v896483 S n A C ⊞₂ v896483 S n B G := by
    have h := w086902 S hA hB (fun α i μ _ => hle α i μ) C G w868705
    rw [w885618] at h
    exact h
  have h0 : w530770 (ρ • w851296 W C) (w851296 W V) = 0 :=
    w145035 w634210 (w521195.smul (w386961 hC.1) ρ) w807590 w737560
  have h3 : w530770 (v896483 S n A C ⊞₂ v896483 S n B G) (w851296 W V) ≤
      w530770 ((v896483 S n A C ⊞₂ v896483 S n B G) ⊞₂ ρ • w851296 W C) (w851296 W V) := by
    have hb := w903466.w828581 (w851296 W V) (v896483 S n A C ⊞₂ v896483 S n B G) (ρ • w851296 W C)
    rw [w903466.w044525 (w851296 W V) (v896483 S n A C ⊞₂ v896483 S n B G), w903466.w044525 (w851296 W V) (ρ • w851296 W C),
      w903466.w044525 (w851296 W V)] at hb
    linarith
  have e1 : (v896483 S n A C ⊞₂ v896483 S n B G) ⊞₂ ρ • w851296 W C =
      v896483 S n A C ⊞₂ (v896483 S n B G ⊞₂ ρ • w851296 W C) := by
    rw [w903466.w661912 (v896483 S n A C) (v896483 S n B G), ← (w408906 w350035 w553639 w983368 hfC w807590).2]
    exact w181844.w867783 w350035 w553639 w983368 hfC w807590
  have e2 : v896483 S n B G ⊞₂ ρ • w851296 W C = v896483 S n B F ⊞₂ ρ • w851296 W C := by
    have h := w717079 S hB (fun α μ _ => hρ α 0 μ) G C w094850
    rw [w748502] at h
    exact h.symm
  have w694113 : v896483 S n A C ⊞₂ (v896483 S n B F ⊞₂ ρ • w851296 W C) =
      v896483 S n B F ⊞₂ (v896483 S n A C ⊞₂ ρ • w851296 W C) :=
    (w181844.w867783 w619831 w320259 w738926 hfC w807590).symm
  have w601808 : w851296 W C = w851296 W (w886509 J) :=
    (w036615.Is.top w413845).symm.trans
      (w036615.Is.top ((w063112.w420725).2 (w787874 J)))
  have hX : w521195 (v896483 S n A C ⊞₂ ρ • w851296 W C) := by
    have hk := w964890.w990904 (W := W) (hfC.w658189 w839042)
    have w195721 : w748083 (w851296 W (w886509 J)) :=
      ⟨J, (w866599 (w063112.w977788 J)).w658189 (w063112.w866709 J)⟩
    have h := (w524001 (w616543 J) ⟨w386961 (w063112.w977788 J), w195721⟩
      ⟨w114564.w555029 J, ⟨J, w114564.w732726 J⟩⟩ w415848 hk ρ).1
    rw [w601808]
    exact h
  have w711305 : v050344 C (v896483 S n A C ⊞₂ ρ • w851296 W C) := w181844.w005887 hfC w807590
  have h5 : w530770 (v896483 S n B F ⊞₂ (v896483 S n A C ⊞₂ ρ • w851296 W C)) (w851296 W V) = w530770 (v896483 S n B F) (w851296 W V) := by
    rw [w903466.w661912]
    exact w352282.w437832 w801168 hX w711305 (w738926.mono (w063112.w918754 F V))
      (w737560.mono (w063112.w240671 F V))
  rw [e1, e2, w694113, h5] at h3
  rw [h2] at h1
  linarith

theorem w506749 {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α))
    (hs : w849085 n s) (hle : ∀ α m μ, a α m μ ≤ s m μ) (g : Matrix σ σ ℤ)
    (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) {Γ : Type}
    {V : w131897 → Γ} (hV : Loc V) :
    w530770 (v896483 S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (w851296 W V) ≤
      w530770 (v896483 S n (fun _ => s) E) (w851296 W V) := by
  have w557112 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have w762987 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [w557112, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  have w344452 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))) := (Matrix.isUnit_iff_isUnit_det _).2 w762987
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ w762987]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ w762987] }
  have w090448 : w369767 fun ω => e (E ω) := hE.comp (w546029 e)
  have w594564 : ∀ v : σ → ZMod (p ^ n),
      w920300.v493898.w642616 (fun x : Unit × σ => x.2) (w344452.unit : Matrix σ σ (ZMod (p ^ n))) v =
        g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v := by
    intro v
    funext t
    simp only [w920300.v493898.w642616]
    split_ifs with h
    · have hc : h.choose.2 = t := h.choose_spec
      simp only [hc, IsUnit.unit_spec, Matrix.mulVec, dotProduct]
    · exact absurd ⟨((), t), rfl⟩ h
  have hgl := w920300.v493898.w531594 S (κ := Unit) (e := fun x : Unit × σ => x.2)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h) (A := fun _ => s) (fun _ => hs)
    (fun _ _ _ => rfl) w344452.unit hE
  simp only [w594564] at hgl
  calc w530770 (v896483 S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (w851296 W V)
      ≤ w530770 (v896483 S n (fun _ => s) fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (w851296 W V) :=
        w279850 S ha (fun _ => hs) hle w090448 hV
    _ = w530770 (v896483 S n (fun _ => s) E) (w851296 W V) := by rw [hgl]

end CharP

section Frame

private theorem w881564 {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : Matrix σ σ ℤ) (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) :
    w369767 fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω := by
  have w557112 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have w762987 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [w557112, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ w762987]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ w762987] }
  exact hE.comp (w546029 e)

end Frame

section Rat

variable (w : w883580.w178017) {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w349349 {sc : w816080} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (hle : ∀ α m μ, a α m μ ≤ s m μ)
    (J : ∀ α, w.w514595 sc (q' α) (a α)) (J' : ∀ α, w.w514595 sc (q α) s) (g : Matrix σ σ ℤ)
    (w220496 : ∀ P ∈ sc.ω.S, IsUnit ((g.det : ℤ) : ZMod (P : ℕ))) {X : ∀ α, w131897 → ZMod (q α)}
    {X' : ∀ α, w131897 → ZMod (q' α)} (hX : w369767 fun ω α => X α ω) (hX' : w369767 fun ω α => X' α ω)
    (w477127 : ∀ α, v780494 (fun ω => w136914 (X' α) ω ≠ ∑ β, g α β * w136914 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : w131897 → Γ}
    (hV : Loc V) (w760078 : H V ≤ sc.T) :
    w530770 (w.v377735 J X') (w851296 w.A.tow058570 V) ≤
      w530770 (w.v377735 J' X) (w851296 w.A.tow058570 V) + 1000 * sc.e * sc.T * Fintype.card σ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h1 : w.v377735 J X' = 0 := by
      unfold w178017.v377735 w381257
      simp [Finset.univ_eq_empty]
    have h2 : w.v377735 J' X = 0 := by
      unfold w178017.v377735 w381257
      simp [Finset.univ_eq_empty]
    rw [h1, h2]
    simp
  obtain ⟨α₀⟩ := hσ
  have hs : w849085 sc.n s := (J' α₀).w321324
  have hT : 100 ≤ sc.T := sc.w487912
  have he : 0 < sc.e := sc.w126749
  have hτ : 0 < sc.τ := sc.w282656
  have w054511 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have w234203 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have w941848 : 1 ≤ √sc.T := by nlinarith only [w054511, w234203, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [w941848, w234203, w054511]
  have w706527 : w225675 (w851296 w.A.tow058570 V) ^ 2 = H V := w761826 hV
  have w900305 : 0 ≤ w225675 (w851296 w.A.tow058570 V) := w603083 _
  have w581550 : w225675 (w851296 w.A.tow058570 V) ≤ √sc.T := by nlinarith only [w706527, w760078, w054511, w900305, w234203]
  have w595136 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨δ, w276276⟩ : ∃ d : ℝ, d = 66 * (Fintype.card σ : ℝ) * sc.e * w225675 (w851296 w.A.tow058570 V) :=
    ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [w276276]; positivity
  have hA := w920300.v476208.w686663.w137585 w J hX' hN
  have hB := w920300.v476208.w686663.w137585 w J' hX hN
  have hP : sc.ω.w953472 (1 / 4) fun P =>
      ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) →
        (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (w136914 (X α)) ω) ≤ sc.τ) →
        w530770 (w.A.w420401 P (w.v377735 J X')) (w851296 (w.A.res P) V) ≤
          1 * w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n s (E α)) (w851296 (w.A.res P) V) + δ := by
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hA hB) (by norm_num) ?_
    rintro P w572634 ⟨w239323, w982678⟩ E w904687 w748464
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w572634
    obtain ⟨Ê, w885934, w006476, w058168⟩ := w920300.v476208.w686663.w368512 g w572634 hX w477127 hq
    obtain ⟨G, hG⟩ : ∃ G : σ → w131897 → ZMod ((P : ℕ) ^ sc.n),
        G = fun α ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) α := ⟨_, rfl⟩
    have w690464 : w369767 fun ω α => G α ω := by
      rw [hG]
      exact w881564 g (w220496 P w572634) w885934
    have w415612 : ∀ α, v780494 (fun ω => G α ω ≠ w398963 _ (w136914 (X' α)) ω) ≤ sc.τ := by
      rw [hG]
      exact w058168
    have w187071 : ∀ α, v780494 (fun ω => Ê α ω ≠ w398963 _ (w136914 (X α)) ω) ≤ sc.τ := fun α =>
      (w006476 α).trans (by linarith)
    have d1 := w239323 G w690464 w415612
    have d2 := w982678 Ê w885934 w187071
    have d3 := w982678 E w904687 w748464
    have hrf : w.A.w420401 P (w851296 w.A.tow058570 V) = w851296 (w.A.res P) V := w405871 P hV
    have w778100 : w225675 (w851296 (w.A.res P) V) = w225675 (w851296 w.A.tow058570 V) := by
      rw [← hrf, v746865.w466093]
    have w970366 : (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (G α)) =
        (w.core P).v133105 (v896483 (w.sys P h7) sc.n a fun ω =>
          g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) := by
      rw [hG]
      simp only [w178017.v439092, dif_pos h7, v896483, w883580.w544622]
    have w234599 : (w381257 Finset.univ fun α => w.v439092 P sc.n s (Ê α)) =
        (w.core P).v133105 (v896483 (w.sys P h7) sc.n (fun _ => s) fun ω β => Ê β ω) := by
      simp only [w178017.v439092, dif_pos h7, v896483, w883580.w544622]
    have hmono := w506749 (w.sys P h7) (fun α => (J α).w321324) hs hle g (w220496 P w572634) w885934 hV
    have w464507 : w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (G α)) (w851296 (w.A.res P) V) ≤
        w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n s (Ê α)) (w851296 (w.A.res P) V) := by
      rw [w970366, w234599, ← (w.core P).w740514 hV, ((w.core P).w870966 _ _).1, ((w.core P).w870966 _ _).1]
      exact hmono
    have L : ∀ x y : (w.A.res P).M.F, w530770 x (w851296 (w.A.res P) V) ≤
        w530770 y (w851296 (w.A.res P) V) + w225675 (w851296 (w.A.res P) V) * dist x y := fun x y => by
      have h1 := w000746 (w851296 (w.A.res P) V) x y
      rw [w903466.w044525 (w851296 (w.A.res P) V), w903466.w044525 (w851296 (w.A.res P) V)] at h1
      exact sub_le_iff_le_add'.mp h1
    have l1 := L (w.A.w420401 P (w.v377735 J X')) (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (G α))
    have w079641 := L (w381257 Finset.univ fun α => w.v439092 P sc.n s (Ê α)) (w.A.w420401 P (w.v377735 J' X))
    have w166225 := L (w.A.w420401 P (w.v377735 J' X)) (w381257 Finset.univ fun α => w.v439092 P sc.n s (E α))
    rw [w778100] at l1 w079641 w166225
    rw [dist_comm] at w079641
    have m1 := mul_le_mul_of_nonneg_left d1 w900305
    have w066881 := mul_le_mul_of_nonneg_left d2 w900305
    have w894543 := mul_le_mul_of_nonneg_left d3 w900305
    rw [w276276]
    nlinarith only [l1, w079641, w166225, m1, w066881, w894543, w464507]
  have key := w920300.v476208.w686663.w198584 w J' hX hq hN hV w760078 (w.v377735 J X') zero_le_one hδ hP
  have hb : (Fintype.card σ : ℝ) * sc.e * w225675 (w851296 w.A.tow058570 V) ≤ (Fintype.card σ : ℝ) * sc.e * sc.T :=
    mul_le_mul_of_nonneg_left (w581550.trans hsq) (by positivity)
  have hp : 0 ≤ sc.e * sc.T * (Fintype.card σ : ℝ) := by positivity
  rw [w276276] at key
  nlinarith only [key, hb, hp]

end Rat

end w920300.v476208
