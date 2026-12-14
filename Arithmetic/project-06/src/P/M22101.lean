import P.M39165
import P.M08461

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 NumberField Module Height w439130.V w439130.V.v748001 w439130.V.v756704 w439130.V.v621234
open w439130.V.w618655 w439130.V.w618655.v477383 w439130.V.w618655.v477383.w326947
open w351061 (ht)
open w439130.w966260.Core (v827334)

theorem w142654 : w326947 := by
  intro w862524 G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C w536946 hcomp w860498 hn hnk w376090
  have hG : w767388 G := hL.1
  obtain ⟨D', w935196, hD'⟩ := family γ Φ B s 𝓜 I g w536946 hcomp w860498 n hn
  set w857491 : ℕ := D' * Fintype.card Φ * g + 1 with w869997
  have w917024 : w857491 ≤ G^[5] g := w959774 hG (by omega) w935196 (by have := w860498.1; omega)
  obtain ⟨e, w687124, he⟩ := hD' k w857491
  have heG : e ≤ G^[7] g := v498324 hG hnk w917024 w687124
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ g' C' r hg' hC' hr w240261 w694793 => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hcard := w860498.1
  obtain ⟨hfin, w725415⟩ := count Φ B s g' (by omega)
  have w253471 : 𝒞 ⊆ {κ : v943885 Φ B s | w216022 g' κ} := fun κ hκ => w240261 κ hκ
  have h𝒞 : 𝒞.Finite := hfin.subset w253471
  have : Fintype 𝒞 := h𝒞.fintype
  have w432181 : Fintype.card 𝒞 ≤ G g' := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard w253471 hfin).trans w725415
  have w649689 : 1 ≤ w857491 := by omega
  set g'' : ℕ := w857491 * g' + D' + G g' with w802994
  have w636682 : g' ≤ g'' := (Nat.le_mul_of_pos_left g' w649689).trans (by omega)
  have w939769 : g'' ≤ G^[8] g' :=
    w475802 hG (w917024.trans (hG.w324033 le_rfl hgg')) (w935196.trans ((hG.v073861
      (hG.v707039 (show g ≤ G^[0] g from le_rfl) ((show n ≤ g by omega).trans le_rfl))).trans (hG.w324033 le_rfl hgg')))
  have w970660 : w857491 * l + (w857491 * D + D') + Fintype.card 𝒞 ≤ g'' := by
    have : w857491 * l + w857491 * D ≤ w857491 * g' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize : ∀ f : 𝒞, w216022 g'' { f.1 with N := w857491 * f.1.N } := fun f =>
    ⟨fun i => ((w240261 f.1 f.2).1 i).trans w636682, by
      have h1 := (w240261 f.1 f.2).2
      show f.1.ε + w857491 * f.1.N ≤ g''
      have h2 : f.1.ε + w857491 * f.1.N ≤ w857491 * g' := by nlinarith
      omega⟩
  obtain ⟨𝒜, w002952, w553300, w819823, w462405⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := w857491 * f.1.N }) (w857491 * l)
    (w857491 * D + D') g'' (w984947 w860498 (hgg'.trans w636682)) w970660 hsize
  have w070144 : 𝒜.w026080 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, w686030, w595275, hR₀⟩ := w694793 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, w795580, w640775, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ w686030 w595275
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ w271546 p _ _ 1 e ∧
        v943885.w042895 𝓜 { f.1 with N := w857491 * f.1.N } (w857491 * l) (w857491 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, w377669, w741944⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ w377669 w741944
    choose R w924505 w897961 using hR
    refine ⟨m, Q, A, R, h, hh, w795580, w640775, fun i => ⟨w282860 (hA i).1 ?_, fun f => ⟨w282860 (w924505 i f) ?_,
      w819823 p n c f (Q i) (R i f) (w897961 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  set w974970 : ℕ := G g'' + 8 * (g' + e + G g' + 1) with w850240
  have w257660 : w974970 ≤ G^[12] g' := w556671 hG w939769 (heG.trans (hG.w324033 le_rfl hgg'))
  have w838071 : g' ≤ w974970 := by omega
  have hsum : n + max e p₀ + e + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
      Fintype.card (v298554 Φ s) + Fintype.card 𝒞 ≤ w974970 := by
    have hmax : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h0)
    linarith
  have w095606 : max (max C C') 0 ≤ (w974970 : ℝ) := by
    have h1 : (g : ℝ) ≤ w974970 := Nat.cast_le.2 (hgg'.trans w838071)
    have h2 : (g' : ℝ) ≤ w974970 := Nat.cast_le.2 w838071
    exact max_le (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have w518737 : 1 ≤ (w974970 : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w838071) hr0.le)
  obtain ⟨ρ, w405464, w857340⟩ := product γ (Fin s) Bool (v298554 Φ s) 𝒞 𝒜 I n (max e p₀) e w974970 1 (max (max C C') 0) r
    trivial hn (w553300 I w536946) w070144 hsum (w344077 w002952 (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ w974970 by omega)) w095606 w518737
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G w974970) : (0 : ℝ) ≤ G w974970) (not_lt.1 h0)
    linarith
  have w534597 : G w974970 ≤ G' g' := hL.le (hG.v073861 w257660) (by norm_num)
  have hGG' : (G w974970 : ℝ) ≤ G' g' := Nat.cast_le.2 w534597
  refine ⟨ρ, w405464.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ J c t ϑ v u a b w351366 hc hcg w370961 w573381 hu hdl hW w298783 ha hb horder
  have w101579 : w067547 (G w974970) F ≤ ρ * J := (((w862524 F).2 (G w974970)).2.2 (G' g') w534597).trans w351366
  have w513829 : 0 ≤ J := by
    have h3 : 0 < ρ * J := lt_of_lt_of_le one_pos (((w862524 F).2 (G' g')).1.trans w351366)
    exact (pos_of_mul_pos_right h3 hρ.le).le
  obtain ⟨d, hd⟩ : ∃ d : ℕ, finrank ℚ F = d := ⟨_, rfl⟩
  rw [hd] at horder
  have w579870 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, w432456, -, -⟩ := w536946 F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW w298783
  have w961853 : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have w176204 : ∀ (κ : v943885 Φ B s) (l₀ D₀ : ℕ), κ.w464261 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (w961853 _)) (pow_ne_zero _ (w961853 _))) (Units.ne_zero _)
  obtain ⟨hD0, w547309, hz, hβ⟩ := w462405 F c t ϑ v u hdl hW w298783
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx w513829
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have w990265 : (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.w464261 𝓜 l D v u ^ w857491 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [v943885.w464261, Units.val_pow_eq_pow_val]
    ring
  have w633301 := w833399 (fun f : 𝒞 => f.1.w464261 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => w176204 _ _ _) (fun f => w961853 _) w857491 D' a' b'
  have hS : w136331 (fun f : 𝒞 => f.1.w464261 𝓜 l D v u) a' b' =
      w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ w136331 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := w985851 w099184 v w961853 (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := w573381 g
      rw [w351061.ht, hd, div_le_iff₀ w579870] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) w513829
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 w579870.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w683248 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ w857491 := by
    have h1 : max C 0 ≤ (g : ℝ) := max_le w376090 (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * Fintype.card Φ * max C 0 ≤ D' * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [w869997]
    push_cast
    linarith
  have w472461 : 1 * (finrank ℚ F : ℝ) * J ≤ w136331 (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ
      (𝒜.β f) / w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [w990265, w633301, hS, hd]
    have w213934 : 0 ≤ (d : ℝ) * J := mul_nonneg w579870.le w513829
    have h1 : (w857491 : ℝ) * (d * J) ≤ w857491 * w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a b := by
      have := mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg w857491 : (0 : ℝ) ≤ w857491)
      linarith [mul_assoc (w857491 : ℝ) d J]
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * w136331 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ w857491 * (d * J) :=
      mul_le_mul_of_nonneg_right w683248 w213934
    nlinarith
  exact w857340 F J c (Sum.elim t fun j => (u j : F)) ϑ a' b' w101579 hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← w432456 i]
        exact (w573381 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (w370961.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 w547309
    (fun f h0 => w176204 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) w472461

end w439130.w906888.w487073.w451509
