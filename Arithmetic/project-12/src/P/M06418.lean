module
public import P.M04412
public import P.M20122
public import P.M28399

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 NumberField Module w351061 Height w439130.V.v756704
open w439130.w966260.Core (v827334)
open Fintype (card)

private theorem w809458 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w398365 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (w809458 hG b))

private theorem w438069 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w659456 {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => w398365 h.1 x) hi b).trans (h.2 b)

private theorem w814784 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w204526 {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w814784 h (hq.2 k)⟩

private theorem w249337 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : v827334 γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : w674945 g 𝓜) : w674945 g' 𝓜 :=
  ⟨hM.1.trans h, w814784 h hM.2.1, w204526 h hM.2.2.1,
    fun f => w204526 h (hM.2.2.2.1 f), fun β => w814784 h (hM.2.2.2.2 β)⟩

private theorem w628373 {γ ι ζ φ : Type} {𝒜 : v748001 γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : w420545 g 𝒜) : w420545 g' 𝒜 :=
  ⟨w814784 h hA.1, w204526 h hA.2.1, fun f i => w204526 h (hA.2.2.1 f i),
    fun f => w204526 h (hA.2.2.2 f)⟩

private theorem w966708 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (w809458 hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem w142654 : w326947 := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C w536946 hcomp w700477 hn hnk w376090
  have w139606 := hG.1
  have mono := w139606.1
  have w547274 := w398365 w139606
  have w570746 := w809458 w139606
  have w240261 := w700477.1
  obtain ⟨D', w935196, hD'⟩ := family γ Φ B s 𝓜 I g w536946 hcomp w700477 n hn
  set w857491 : ℕ := D' * card Φ * g + 1 with w869997
  obtain ⟨e, w687124, he⟩ := hD' k w857491
  have hgm : g ≤ G (G g) := (w547274 g).trans (w547274 _)
  have w671276 : D' ≤ G (G g) := by
    refine w935196.trans (mono ?_)
    have := w966708 w139606 g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have w551413 : w857491 ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := w570746 (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have w337467 : e ≤ G (G (G (G (G g)))) := by
    refine w687124.trans (mono ?_)
    have h1 := w966708 w139606 (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (w547274 _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, w337467.trans (w659456 hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize w694793
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have w665333 : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with w749989
  have w840669 : g' ≤ b := (w547274 g').trans ((w547274 _).trans (w547274 _))
  have w611138 : w857491 ≤ b := w551413.trans (mono (mono (mono hgg')))
  have w491870 : D' ≤ b := w671276.trans ((mono (mono hgg')).trans (w547274 _))
  have hcb : card 𝒞 ≤ b := w665333.trans (mono ((w547274 g').trans (w547274 _)))
  have hb1 := w570746 b
  have w222481 : w857491 * l + (w857491 * D + D') + card 𝒞 ≤ G b := by
    have h1 : w857491 * l ≤ b * b := Nat.mul_le_mul w611138 (by omega)
    have h2 : w857491 * D ≤ b * b := Nat.mul_le_mul w611138 (by omega)
    nlinarith
  have w394419 : ∀ f : 𝒞, w216022 (G b) { f.1 with N := w857491 * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (w840669.trans (w547274 b)), ?_⟩
    have h3 : w857491 * f.1.N ≤ b * b := Nat.mul_le_mul w611138 (by omega)
    change f.1.ε + w857491 * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, w084626, w553300, w819823, w462405⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := w857491 * f.1.N })
    (w857491 * l) (w857491 * D + D') (G b) (w249337 (hgg'.trans (w840669.trans (w547274 b))) w700477) w222481
    w394419
  have w070144 : 𝒜.w026080 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, w686030, w595275, hR₀⟩ := w694793 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, w795580, w640775, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ w686030 w595275
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ w271546 p _ _ 1 e ∧
        v943885.w042895 𝓜 { f.1 with N := w857491 * f.1.N } (w857491 * l) (w857491 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, w377669, w741944⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ w377669 w741944
    choose R w924505 w897961 using hR
    refine ⟨m, Q, A, R, h, hh, w795580, w640775, fun i => ⟨w282860 (hA i).1 ?_,
      fun f => ⟨w282860 (w924505 i f) ?_, w819823 p n c f (Q i) (R i f) (w897961 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with w361927
  have w327851 : b ≤ g₂ := (w547274 b).trans (w547274 _)
  have w859303 : e ≤ g₂ := w337467.trans (mono (mono (mono (mono (mono hgg')))))
  have w027089 : 4 ≤ g₂ := w438069 w139606 _
  have w826957 : g₂ ≤ G g₂ := w547274 g₂
  have w211822 : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (v298554 Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [v298554, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := w966708 w139606 g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ w027089
    omega
  have w939040 : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (w840669.trans (w327851.trans w826957))
  have w418684 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast w840669.trans (w327851.trans w826957)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, w857340⟩ := product γ (Fin s) Bool (v298554 Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (w553300 I w536946) w070144 w211822 (w628373 w826957 w084626)
    (by rw [mul_one]; exact_mod_cast (w027089.trans w826957).trans' (by norm_num))
    (max_le (max_le (w376090.trans w939040) (hC'.trans w418684)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right w418684 hr0.le))
  have w083854 : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have w616420 : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast w659456 hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right w616420 w083854.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg w370961 w573381 hu hdl hW w298783 ha hb horder
  have w513829 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) w083854.le).le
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
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have w990265 : (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.w464261 𝓜 l D v u ^ w857491 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [v943885.w464261, Units.val_pow_eq_pow_val]
    ring
  have hsum := w833399 (fun f : 𝒞 => f.1.w464261 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => w176204 _ _ _) (fun f => w961853 _) w857491 D' a' b'
  have hS : w136331 (fun f : 𝒞 => f.1.w464261 𝓜 l D v u) a' b' =
      w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ w136331 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := w985851 w099184 v w961853 (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := w573381 g
      rw [w351061.ht, hd, div_le_iff₀ w579870] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) w513829
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 w579870.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w683248 : (D' : ℝ) * card Φ * max C 0 + 1 ≤ w857491 := by
    have w906346 : max C 0 ≤ (g : ℝ) := max_le w376090 (Nat.cast_nonneg g)
    rw [w869997]
    push_cast
    gcongr
  have w472461 : 1 * J ≤ w136331 (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [w990265, hsum, hS]
    have w213934 : 0 ≤ (d : ℝ) * J := mul_nonneg w579870.le w513829
    have h1 : (w857491 : ℝ) * (d * J) ≤ w857491 * w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * w136331 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ w857491 * (d * J) :=
      mul_le_mul_of_nonneg_right w683248 w213934
    have w110546 : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast w579870
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left w513829 w110546
    linarith
  have w357194 : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact w857340 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← w432456 i]
        exact (w573381 _).trans (hle _ w357194)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (w370961.trans (hle _ w357194)) hD0 w547309
    (fun f h0 => w176204 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) w472461

end w439130.V.w618655.v477383
