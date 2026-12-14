module
public import P.M50425
public import P.M98087

@[expose] public section

noncomputable section

open NumberField Module
open w439130.V.w618655

namespace w439130.w250134.w453766

def w899883 (m d c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E],
      finrank K E = m → ∀ (N : w613020 K E) (M : Submodule (𝓞 K) E), M.FG → Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (u : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        w707386 N M u lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c

theorem w899883.v639272 {G : ℕ → ℕ} (hG : w767388 G) {m d c : ℕ} (hm : m ≤ c) (hd : d ≤ c)
    (h : w899883 m d c) : w899883 (m + 1) d (G^[18] c) := by
  have hdc := hd
  have w171211 := hm
  have hc' := h
  have w004968 : d ≤ G^[6] c := hG.v558824 6 hdc
  have w829658 : m ≤ G^[6] c := hG.v558824 6 w171211
  have w833170 : c ≤ G^[6] c := hG.v558824 6 le_rfl
  unfold w899883 at hc' ⊢
  intro K _ _ hd E _ _ _ _ _ hE N M hFG w477261
  have hD := w549026 K
  set D : ℝ := ((discr K).natAbs : ℝ) with w134855
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
  obtain ⟨f, hfM, w029106, lam, w605702, w858944, w159613⟩ := 
    w689250 w231787 K E N M hFG w477261 hnt
  obtain ⟨I, I₁, w230368, hI₁, hnorm, hint⟩ := w126953 w231787 K E M f hFG hfM w029106
  obtain ⟨w244180, w766263⟩ := 
    w822940 w602668 K E N M f lam I I₁ w029106 w605702 w230368 hnorm w858944 w159613
  obtain ⟨N', w094685, w423175⟩ := w058039 K E N f
  have w745764 : finrank K (E ⧸ Submodule.span K {f}) = m := by
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
    rw [finrank_span_singleton w029106, hE] at h1
    omega
  have w259076 : (w427673 M f).FG := hFG.map _
  have w487726 :
      Submodule.span K (w427673 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
    have hcoe : (w427673 M f : Set (E ⧸ Submodule.span K {f})) =
        (Submodule.span K {f}).mkQ '' (M : Set E) := by
      simp [w427673]
    rw [hcoe, Submodule.span_image, w477261, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨ι, hι, b', w952561, I', C', w532387, w320015, w017805, w359864⟩ :=
    hc' K hd (E ⧸ Submodule.span K {f}) w745764 N' (w427673 M f) w259076 w487726
  obtain ⟨w419398, w078144, w345829, hint', w392812, w011941⟩ := w532387
  obtain ⟨κ, w169478, w215941, w511750, w456188⟩ := w352838 hG (i := 0) (b := c) K (by rw [hd]; exact hdc)
  rw [hd] at w456188
  have hcard : Fintype.card ι = m := by
    rw [← w745764, Module.finrank_eq_card_basis b']
  obtain ⟨b, w055743, w807388, w774095, w946189⟩ := w506999 K E N M f κ N' b' w511750 hfM w029106 w423175 w419398
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
  have w800715 : ∀ a, lam ≤ 8 * Q * C' * w952561 a := by
    intro a
    have w630804 : b (some a) ∈ M := w774095 _
    have hsn : b (some a) ∉ Submodule.span K {f} := by
      intro hmem
      have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [w807388 a] at this
      exact b'.ne_zero a this
    choose t ht using fun w => w423175 w (b (some a))
    obtain ⟨w, hw⟩ := w483723 K E N M Q f lam w456188 hfM w858944 w159613 (b (some a)) w630804 hsn t
    have ht := ht w
    rw [w807388 a] at ht
    have w974735 := (w392812 a w).2
    have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    nlinarith
  have w975611 : (0 : ℝ) ≤ C' := by linarith
  have w336326 : (0 : ℝ) ≤ κ := by linarith
  set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
  have w119098 : 1 ≤ C'' := by
    have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
    nlinarith
  have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * w952561 a := by
    intro a w
    have h1 := w946189 a w
    have h2 := (w392812 a w).2
    have h3 := w858944 w
    have h4 := w800715 a
    have hla := w078144 a
    calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
      _ ≤ 2 * (C' * w952561 a) + κ * lam := by gcongr
      _ ≤ 2 * (C' * w952561 a) + κ * (8 * Q * C' * w952561 a) := by gcongr
      _ = C'' * w952561 a := by rw [hC'']; ring
  set δ : ℝ := 2 ^ d * D with hδ
  have hδ1 : 1 ≤ δ := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  rw [hd] at w244180 w766263
  subst w055743
  have w637352 := w672601 K E N b N' b' w952561 lam δ C' C'' w094685 w807388 w078144 w605702 w975611 (by linarith)
    w011941 w766263 hlift
  have w016253 := w959132 K E M b b' I₁ I' w774095 w807388 (fun a ha => hint a ((w230368 a).2 ha)) hint'
  rw [hcard] at w637352
  set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with w517777
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w639553 : δ ≤ C := by
    have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
    nlinarith
  have w821773 : 1 ≤ C := le_trans hδ1 w639553
  have w404331 : ∀ a : ι, C' * C'' ≤ C := by
    intro a
    have hm1 : (1 : ℝ) ≤ m := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
      rw [hcard] at this
      exact_mod_cast this
    have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
      have : 0 ≤ C' * C'' := by positivity
      nlinarith
    have h2 : (m : ℝ) * C' * C'' ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    linarith
  have w617854 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [w404331 a]
  have w921538 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [w404331 a]
  have hN := N.v479103
  have hcs := w772079 hG (i := 6) (w380176 := G^[6] c) w004968 w829658 le_rfl w833170
    (Int.natAbs_pos.mpr (discr_ne_zero K)) w169478 w215941 w320015 w359864
  refine ⟨Option ι, inferInstance, b, fun o => o.elim lam w952561, I₁ * I', C,
    ⟨w774095, ?_, ?_, ?_, ?_, ?_⟩, w821773, ?_, ?_⟩
  · rintro (_ | a)
    · exact w605702
    · exact w078144 a
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · exact w016253
  · rintro (_ | a) w
    · refine ⟨?_, ?_⟩
      · change lam / C ≤ N.toFun w (b none)
        rw [div_le_iff₀ (by linarith)]
        have h1 := w766263 w
        have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
          mul_le_mul_of_nonneg_right w639553 (hN _ _)
        linarith
      · change N.toFun w (b none) ≤ C * lam
        have h1 := w858944 w
        have h2 : lam ≤ C * lam := le_mul_of_one_le_left w605702.le w821773
        linarith
    · refine ⟨?_, ?_⟩
      · change w952561 a / C ≤ N.toFun w (b (some a))
        have h1 := (w392812 a w).1
        have h2 := w094685 w (b (some a))
        rw [w807388 a] at h2
        have h3 : w952561 a / C ≤ w952561 a / C' :=
          div_le_div_of_nonneg_left (w078144 a).le (by linarith) (w617854 a)
        linarith
      · change N.toFun w (b (some a)) ≤ C * w952561 a
        exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (w921538 a) (w078144 a).le)
  · rintro (_ | a) w s
    · exact (w637352 w s).1
    · change w (b.repr s (some a)) ≤ C * N.toFun w s / w952561 a
      have h1 := (w637352 w s).2 a
      have h2 : C' * N.toFun w s / w952561 a ≤ C * N.toFun w s / w952561 a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (w617854 a) (hN w s)) (w078144 a).le
      linarith
  · have h := hcs.2
    have w638233 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
    have w051336 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul w244180 w017805 w051336 (by positivity)) h
  · have h := hcs.1
    exact h

end w439130.w250134.w453766
