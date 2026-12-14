module
public import P.M04412
public import P.M35996
public import P.M20122
public import P.M28399

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 NumberField Module w351061 Height w439130.V.v748001 w439130.V.v756704 w439130.V.v621234
open w439130.w966260.Core (v827334)

namespace w326947

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w069882 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g q)
    (hg : g ≤ g') : w596923 g' q :=
  ⟨h.1.trans hg, fun k => w586498 (h.2 k) hg⟩

theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : v827334 γ s Φ B}
    {g g' : ℕ} (h : w674945 g 𝓜) (hg : g ≤ g') : w674945 g' 𝓜 :=
  ⟨h.1.trans hg, w586498 h.2.1 hg, w069882 h.2.2.1 hg, fun f => w069882 (h.2.2.2.1 f) hg,
    fun β => w586498 (h.2.2.2.2 β) hg⟩

theorem w344077 {γ ι ζ φ : Type} {𝒜 : v748001 γ ι ζ φ} {g g' : ℕ} (h : w420545 g 𝒜) (hg : g ≤ g') :
    w420545 g' 𝒜 :=
  ⟨w586498 h.1 hg, w069882 h.2.1 hg, fun f i => w069882 (h.2.2.1 f i) hg,
    fun f => w069882 (h.2.2.2 f) hg⟩

variable {G : ℕ → ℕ}

theorem w959774 (hG : w767388 G) {g n D' φ : ℕ} (hn : n ≤ g) (hD : D' ≤ G (g + n)) (hφ : φ ≤ g) :
    D' * φ * g + 1 ≤ G^[5] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.v707039 h0 (hn.trans h0)
  have h2 : D' ≤ G^[2] g := hD.trans (hG.v073861 h1)
  have h3 : D' * φ ≤ G^[3] g := hG.v904578 h2 (hG.up (hφ.trans h0) (by norm_num))
  have h4 : D' * φ * g ≤ G^[4] g := hG.v904578 h3 (hG.up h0 (by norm_num))
  exact hG.v707039 h4 (by have := hG.w877084 4 g; omega)

theorem v498324 (hG : w767388 G) {g n k a e : ℕ} (hnk : n + k ≤ g) (ha : a ≤ G^[5] g) (he : e ≤ G (g + n + k + a)) :
    e ≤ G^[7] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.v707039 h0 (by omega)
  have h2 : g + n + k ≤ G^[2] g := hG.v707039 h1 (hG.up (show k ≤ G^[0] g by omega) (by norm_num))
  have w911673 : g + n + k + a ≤ G^[6] g := hG.v707039 (hG.up h2 (by norm_num)) ha
  exact he.trans (hG.v073861 w911673)

theorem w475802 (hG : w767388 G) {g' a D' : ℕ} (ha : a ≤ G^[5] g') (hD : D' ≤ G^[2] g') :
    a * g' + D' + G g' ≤ G^[8] g' := by
  have w911673 : a * g' ≤ G^[6] g' := hG.v904578 ha (hG.w016201 5 g')
  have h7 : a * g' + D' ≤ G^[7] g' := hG.v707039 (hG.up w911673 (by norm_num)) (hG.up hD (by norm_num))
  exact hG.v707039 h7 (hG.up (hG.v073861 (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))

theorem w556671 (hG : w767388 G) {g' h e : ℕ} (hh : h ≤ G^[8] g') (he : e ≤ G^[7] g') :
    G h + 8 * (g' + e + G g' + 1) ≤ G^[12] g' := by
  have w376869 : g' + e ≤ G^[8] g' := hG.v707039 (hG.w016201 7 g') he
  have w004267 : g' + e + G g' ≤ G^[9] g' :=
    hG.v707039 w376869 (hG.up (hG.v073861 (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))
  have w754179 : g' + e + G g' + 1 ≤ G^[10] g' := hG.v707039 w004267 (by have := hG.w877084 9 g'; omega)
  have w206190 : 8 * (g' + e + G g' + 1) ≤ G^[11] g' :=
    hG.v904578 (by have := hG.w877084 10 g'; omega) w754179
  exact hG.v707039 (hG.up (hG.v073861 hh) (by norm_num)) w206190

end w326947

open w326947 in
theorem w142654 : w326947 := by
  intro G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C w536946 hcomp w860498 hn hnk w376090
  have hG : w767388 G := hL.1
  obtain ⟨D', w935196, hD'⟩ := family γ Φ B s 𝓜 I g w536946 hcomp w860498 n hn
  set w857491 : ℕ := D' * Fintype.card Φ * g + 1 with w869997
  have w917024 : w857491 ≤ G^[5] g := w959774 hG (by omega) w935196 (by have := w860498.1; omega)
  obtain ⟨e, w687124, he⟩ := hD' k w857491
  have heG : e ≤ G^[7] g := v498324 hG hnk w917024 w687124
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ d g' C' r hg' hC' hr w240261 w694793 => ?_⟩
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
  have hsum : n + max e p₀ + e + d + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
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
  obtain ⟨ρ, w405464, w857340⟩ := product γ (Fin s) Bool (v298554 Φ s) 𝒞 𝒜 I n (max e p₀) e d w974970 1 (max (max C C') 0) r
    trivial hn (w553300 I w536946) w070144 hsum (w344077 w002952 (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ w974970 by omega)) w095606 w518737
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G w974970) : (0 : ℝ) ≤ G w974970) (not_lt.1 h0)
    linarith
  have hGG' : (G w974970 : ℝ) ≤ G' g' := Nat.cast_le.2 (hL.le (hG.v073861 w257660) (by norm_num))
  refine ⟨ρ, w405464.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg w370961 w573381 hu hdl hW w298783 ha hb horder
  have w513829 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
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
  have w472461 : 1 * J ≤ w136331 (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [w990265, w633301, hS]
    have w213934 : 0 ≤ (d : ℝ) * J := mul_nonneg w579870.le w513829
    have h1 : (w857491 : ℝ) * (d * J) ≤ w857491 * w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * w136331 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ w857491 * (d * J) :=
      mul_le_mul_of_nonneg_right w683248 w213934
    have hdn : 0 < d := by exact_mod_cast w579870
    have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left w513829 w110546
    linarith
  exact w857340 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← w432456 i]
        exact (w573381 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (w370961.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 w547309
    (fun f h0 => w176204 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) w472461

end w439130.V.w618655.v477383
