import P.M89658
import P.M40766
import P.M77512
import P.M26108

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w357961.w080701
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)

namespace w508206

private theorem w057490 {A : v166225} {n : ℕ} (S : v501792 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    w113447 S (w272303 a a) 0 = √2 * w113447 S a 0 := by
  unfold w113447 w915440
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, w272303, v376252]
  ring

private theorem w365919 {τ : Type} [Fintype τ] (Z : τ → v936915) : w932892 Z Z 0 := by
  simp [w932892, w080701.v780494]

private theorem w766499 {A : v166225} {𝒜 𝒜' σ σ' : Type} (P : A.w682678) (w : σ → 𝒜 → A.v129527)
    (w' : σ' → 𝒜' → A.v129527) (hw : w999350 P w) (hw' : w999350 P w') : w999350 P (w286084 w w') := by
  unfold w999350 w012146 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (w080701.w702044 (P.1 : ℕ))
    (w080701.w702044 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, w286084]

private theorem w663655 {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => w264735 w α ∘ Sum.inr) =
      w286084 (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl

private theorem w169532 {A : v166225} {𝒮 𝒜 σ : Type} (P : A.w682678) (w : σ → 𝒮 ⊕ 𝒜 → A.v129527)
    (h : w999350 P fun α => w α ∘ Sum.inr) : w999350 P fun α => w264735 w α ∘ Sum.inr := by
  rw [w663655]
  exact w766499 P _ _ h h

private theorem w037918 {A : v166225} {𝒮 𝒜 σ : Type} (P : A.w682678) (w : σ → 𝒮 ⊕ 𝒜 → A.v129527)
    (h : w999350 P fun α => w α ∘ Sum.inr) : w999350 P (w264735 w) := by
  have h2 := w169532 P w h
  unfold w999350 w012146 at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (w080701.w702044 (P.1 : ℕ)) (w080701.w702044 (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2

private theorem w359721 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    w673423 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (w264735 w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [v489398, Fintype.sum_sum_type, w264735]

private theorem w644979 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    w673423 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (w264735 w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [v489398, Fintype.sum_sum_type, w264735]

end w508206

theorem w504229 : w518033 := by
  intro w411657 transfer w656394 w929565 w223887 A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    w512847 w743437 w901225 w750698 w617340 hy hc
  obtain ⟨w286635, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, w021920, w355389, -, -, w890561, -⟩ := w439130.E.w730737
  obtain ⟨V, I'', w941438, hV⟩ := w021920 (I₀ ∪ I) z
  have w578199 : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset v642603) : Set v642603) := by
    rintro (s | α)
    · exact (w901225 s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (w750698 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have w651147 : w931289 (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := w355389 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV w941438 (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) w578199 w512847 (fun _ => le_rfl)
      (by simp [v780494])
    have h2 : w931289 (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : w931289 Z z 0 := hComp _ _ _ w512847 Function.Embedding.inr
  obtain ⟨g, w994600, hoff⟩ := w890561 Z V (I ∪ I'') 0
    (fun α => (w750698 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have w359123 : Disjoint I₀ (I ∪ I'') :=
    Finset.disjoint_union_right.2 ⟨w743437, w941438.mono_left Finset.subset_union_left⟩
  have w028350 : w746031 I₀ g :=
    w080701.Renaming.w238273 w994600 w359123.symm (w080701.w063112.w866709 I₀)
  have w532320 : ∀ s, w205776 g (Z₀ s) = Z₀ s := fun s => w080701.Renaming.w238273 w994600 w359123.symm (w901225 s)
  have w806675 : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset v642603) : Set v642603) := by
    rintro (α | α)
    · exact (w750698 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have w456755 : ∀ {τ : Type} [Fintype τ] (X : τ → v936915), w060389 1 X = X :=
    fun X => funext fun _ => w080701.w046331.w708128 _
  have hQ : c ≤ K.Q ^ 200 := by
    have w264636 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num)
    omega
  have w727006 := w223887 K hK
  have w208385 : K.w143539 c (g • y) := (w727006.mv g y w286635.1).2.2.1 c w286635
  have ht := transfer K.S y (g • y) (w727006.low c y w286635 hQ) (w727006.low c (g • y) w208385 hQ)
  refine ⟨g, V, I ∪ I'', w028350, w359123, w806675, fun P => w508206.w169532 P w (w617340 P), w651147, ⟨?_, ?_⟩,
    w508206.w057490 K.S a⟩
  · have h := w727006.box c c y (g • y) w286635 w208385 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (w411657 K.S).mono ((w411657 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.w209095, hK.w837146]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := w508206.w037918 P w (w617340 P)
      have mk := w929565 K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.w557519 P (Sum.elim Z₀ (Sum.elim Z V)) (w264735 w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : v987712 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 w512847.1
          (by rw [w456755, happ]; exact w508206.w365919 _) (w508206.w359721 w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.w557519 P (Sum.elim Z₀ (Sum.elim Z V)) (w264735 w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have w325487 : w932892 (w060389 g (Sum.elim Z₀ Z))
            (v987712 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have w000881 : (fun ω => ∃ β, w060389 g (Sum.elim Z₀ Z) β ω ≠
              v987712 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, w060389 g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (w532320 s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold w932892
          rw [w000881]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 w512847.1 w325487 (w508206.w644979 w)
        simpa only [sub_zero] using this
      have hL : K.S.w557519 P (Sum.elim Z₀ (Sum.elim Z V)) (w264735 w)
          (w272303 a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((w656394 K.S P (w264735 w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.w557519 P (Sum.elim Z₀ (Sum.elim Z V)) (w264735 w)
          (w272303 (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((w656394 K.S P (w264735 w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (w929565 K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.v159054 hR' hd
      have hw : w272303 a (0 : σ × Fin n → ℝ≥0) + w272303 0 a = w272303 a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [w272303]
      rw [hw] at hsum
      exact (w929565 K.S P _ _ _ _ _ _ hP hsum).w305471 _ _ _
        (by rw [dist_self]; linarith [hK.w326564]) le_rfl

end w439130.w906888.w682013.v992012
