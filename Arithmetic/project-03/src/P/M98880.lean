module
public import P.M57667
import P.M95256

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 Finset

private lemma w751676 {a d g e w205792 Uc : ℕ} (hΦ : w205792 ≤ a * (4 * d + 1) + (2 * g + 1) + g + e)
    (hU : Uc ≤ g * (a * (4 * d + 1)) + g * (2 * g + 1) + g * g + 2 + g) :
    w205792 + Uc ≤ (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) + g ^ 2 + 2 := by
  have h1 : (g + 1) * (a * (4 * d + 1)) ≤ (3 * g + 3) * (a * (4 * d + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h2 : (2 * g + 2) * 2 ≤ (2 * g + 2) * (4 * d + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 3 * g ^ 2 + 5 * g + 3 ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) := by
    have : (3 * g + 3) * ((2 * g + 2) * 2) ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) :=
      Nat.mul_le_mul_left _ h2
    nlinarith
  have h3 : e ≤ (3 * g + 3) * e := Nat.le_mul_of_pos_left _ (by omega)
  have w354342 : (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) = (3 * g + 3) * (a * (4 * d + 2)) +
      (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) + (3 * g + 3) * e := by ring
  have hsum : w205792 + Uc ≤ (g + 1) * (a * (4 * d + 1)) + (3 * g ^ 2 + 5 * g + 3) + e := by
    have : (g + 1) * (a * (4 * d + 1)) = g * (a * (4 * d + 1)) + a * (4 * d + 1) := by ring
    have : g * (2 * g + 1) + g * g = 3 * g ^ 2 + g := by ring
    omega
  omega

open w569964 in
public theorem w095956 : w870689 := by
  unfold w870689 w625030 w142624
  intro hInv w065240 w669700 w497603 w234977 w851231 w516866 hPow w919633 w189319 w241891 w913307 w105028
  intro hPG w134236 w482950 w647901 w004449 w762939 w875129 w378007 w707638 w094850 G G' w922230 w188411 w146159 w988771 hFH w928473 w655704
  unfold w129748
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j w712974 hH hq w851784 hIdx hM
  classical
  have w771365 : v686540 𝓑 P₀ y g H := w587752 w712974 hH
  have w864562 : w767388 G := w922230.1
  obtain ⟨hlt, -, -, -, -, -⟩ := w482950 G w864562
  obtain ⟨w369169⟩ := w647901 F K w712974.w482450 𝓑.D (𝓑.v185394 ⊕ Empty)
  obtain ⟨w488112, w815141⟩ := w004449 F K 𝓑.D (𝓑.v185394 ⊕ Empty) w369169 (Sum.elim q Empty.elim) (by
    rintro (b | e) f hf
    · exact (hq b).1 f hf
    · exact e.elim)
  set k' : ℕ := 2 ^ Fintype.card 𝓑.v185394 * (k + 1) - 1 with hk'
  set D₀ : ℕ := G (g + k') with w341762
  set D₁ : ℕ := G (g + D₀) with w731726
  have w980864 : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.2 (by
    have := hlt (g + k'); omega)
  have w384468 : w528823 ⊥ (D₁.factorial ^ 2) (w877423 w369169 w488112 D₀ D₁) :=
    w516866 w762939 G w988771 F K 𝓑 P₀ y g D₀ H q w369169 w488112 w771365 hq w851784 w815141 w980864
  obtain ⟨Γ, w600285, w250504, w812023⟩ := w928473 F K 𝓑 P₀ y g H q w369169 w488112 w771365 hq w851784 w815141
  obtain ⟨e₀, he₀, D, w554284, w781160, hφ⟩ :=
    w669700 w497603 w762939 G w988771 F K 𝓑 P₀ y g D₀ H q w369169 w488112 w771365 hq w851784 w815141 hIdx w980864
  set w810378 : MvPolynomial 𝓑.v185394 F := w953457 w488112 (w470916 w369169 e₀ D) with w244673
  set φ : K := MvPolynomial.aeval 𝓑.s w810378 with w121837
  set p : ℕ := D₁.factorial ^ 2 / D ^ 2 with hp
  have w348293 : 1 ≤ D := w980864.trans w554284
  have w105227 : D ^ 2 * p = D₁.factorial ^ 2 :=
    Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.dvd_factorial w348293 w781160) 2)
  have w725063 : w810378.IsHomogeneous (D ^ 2) := w948720 w488112 ((w762939 F K 𝓑 Empty w369169).2 e₀ D).1
  have w957560 : w810378 ^ p ∈ w877423 w369169 w488112 D₀ D₁ := by
    unfold w877423
    exact Finset.mem_image.2 ⟨(e₀, D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he₀),
      Finset.mem_Icc.2 ⟨w554284, w781160⟩⟩, rfl⟩
  obtain ⟨w151739, w714040, w293208, w007513⟩ :=
    w105028 w497603 w762939 G G' w922230 w188411 F K 𝓑 P₀ y g H q w369169 w488112 w771365 hq w851784 w815141
  set L : ℕ := 4 * D₁ with hL
  set g'' : ℕ := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
    D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) with w988809
  set w900349 : ℕ := G g'' with w160814
  set N : ℕ := 2 ^ w900349 * L.factorial ^ w900349 with hN
  have w349006 : Fintype.card 𝓑.v185394 ≤ g := w712974.card_le
  obtain ⟨w858269, w971503, w643057, w101995, w529457, w553107⟩ := w319290 w482950 w922230 g k (Fintype.card 𝓑.v185394) w349006
  have w581730 : G (g + D₁) + 2 * g + 1 ≤ G' (g + k) := w101995
  have w152520 : 0 ≤ H := by
    obtain ⟨b₀⟩ := hIdx
    exact (w051990 _).trans ((hq b₀).2.2 𝓑.t (Or.inl rfl)).2
  have w318822 : (w877423 w369169 w488112 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
    unfold w877423
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg1 : D₁.factorial ^ 2 + (w877423 w369169 w488112 D₀ D₁).card + Fintype.card 𝓑.v185394 ≤ g'' := by
    rw [w988809]; omega
  have hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'' := by rw [w988809]; omega
  have hMg : Fintype.card M + Fintype.card 𝓑.v185394 ≤ g'' := by rw [w988809]; omega
  have w655933 : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.v185394 * ((k : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ Fintype.card 𝓑.v185394 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hk']; push_cast [Nat.cast_sub h1]; ring
  have hkk' : k ≤ k' := by
    rw [hk']
    have : k + 1 ≤ 2 ^ Fintype.card 𝓑.v185394 * (k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  set w721892 : Finset K := (Γ ×ˢ Finset.range (L + 1)).image fun w357546 => 𝓑.D^[w357546.2] w357546.1 with w755903
  set cs : Finset F := Finset.univ.image (fun b => v080867 (q b) 𝓑.t) ∪
    (Finset.range (Fintype.card 𝓑.v185394 + 1)).image (fun e : ℕ => (e : F)) with hcs
  set w879484 : Finset K := cs.image fun c => 𝓑.t - algebraMap F K c with hTs
  have w332429 : (0 : F) ∈ cs := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by simp⟩)
  set w779472 : Finset K := w810378.support.image fun β => algebraMap F K (w810378.coeff β) with hCs
  set w798893 : Finset K := w721892 ∪ w879484 ∪ Finset.univ.image 𝓑.s ∪ w779472 with w849675
  set Φ : Fin w798893.card → K := fun f => (w798893.equivFin.symm f : K) with hΦ
  have w361728 : ∀ f, f ∈ w798893 → ∃ f', Φ f' = f := fun f hf => ⟨w798893.equivFin ⟨f, hf⟩, by simp [hΦ]⟩
  have w178901 : ∀ f', Φ f' ∈ w798893 := fun f' => (w798893.equivFin.symm f').2
  set hh : M → P.L := fun i => P.x (.inr i) φ ^ p with w502788
  set w383021 : Finset P.L := (Finset.univ ×ˢ w721892.filter (· ≠ 0)).image fun w134197 => P.x (.inr w134197.1) w134197.2
  set w851666 : Finset P.L := (Finset.univ ×ˢ w879484).image fun w134197 => P.x (.inr w134197.1) w134197.2
  set w732818 : Finset P.L := ((Finset.univ : Finset (M × M)).filter fun w281353 => w281353.1 ≠ w281353.2).image
    fun w281353 => P.x (.inr w281353.1) 𝓑.t - P.x (.inr w281353.2) 𝓑.t
  set w757880 : P.L := (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det with w953043
  set 𝒰 : Finset P.L := w383021 ∪ w851666 ∪ w732818 ∪ {w757880, 1} ∪ Finset.univ.image hh with h𝒰
  set Ξ : M → Finset P.L := fun i =>
    ((Γ ×ˢ Finset.range L).filter fun w357546 => 𝓑.D^[w357546.2 + 1] w357546.1 ≠ 0).image
      (fun w357546 => P.x (.inr i) (𝓑.D^[w357546.2] w357546.1)) ∪ w879484.image (P.x (.inr i)) with w943557
  refine ⟨w798893.card, Φ, Γ, 𝒰, w151739, Ξ, hh, D₁.factorial ^ 2, N, ∅, ?_, ?_, ?_, ?_, ?_, w714040, w293208, ?_, ?_,
    by positivity, by positivity, ?_, by simp, ?_⟩
  ·
    have w564293 : (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) := w971503
    have w383477 : w721892.card ≤ G g * (4 * D₁ + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul w600285 (by rw [hL])
    have w590516 : cs.card ≤ 2 * g + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun b => v080867 (q b) 𝓑.t).card ≤ g :=
        Finset.card_image_le.trans (by simpa using w349006)
      have h2 : ((Finset.range (Fintype.card 𝓑.v185394 + 1)).image fun e : ℕ => (e : F)).card ≤ g + 1 :=
        Finset.card_image_le.trans (by simpa using w349006)
      omega
    have w444516 : w879484.card ≤ 2 * g + 1 := Finset.card_image_le.trans w590516
    have w890153 : (Finset.univ.image 𝓑.s).card ≤ g := Finset.card_image_le.trans (by simpa using w349006)
    have w083923 : w779472.card ≤ (D₁ ^ 2 + 1) ^ g := by
      refine Finset.card_image_le.trans ((w946831 w725063).trans ?_)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left w781160 2) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) w349006)
    have w140745 : w798893.card ≤ G g * (4 * D₁ + 1) + (2 * g + 1) + g + (D₁ ^ 2 + 1) ^ g := by
      rw [w849675]
      have := Finset.card_union_le (w721892 ∪ w879484 ∪ Finset.univ.image 𝓑.s) w779472
      have := Finset.card_union_le (w721892 ∪ w879484) (Finset.univ.image 𝓑.s)
      have := Finset.card_union_le w721892 w879484
      omega
    have hUc : 𝒰.card ≤ g * (G g * (4 * D₁ + 1)) + g * (2 * g + 1) + g * g + 2 + g := by
      have e1 : w383021.card ≤ g * (G g * (4 * D₁ + 1)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM ((Finset.card_filter_le _ _).trans w383477)
      have e2 : w851666.card ≤ g * (2 * g + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM w444516
      have w694113 : w732818.card ≤ g * g := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul hM hM
      have w033666 : ({w757880, 1} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have w574061 : (Finset.univ.image hh).card ≤ g := Finset.card_image_le.trans (by simpa using hM)
      rw [h𝒰]
      have := Finset.card_union_le (w383021 ∪ w851666 ∪ w732818 ∪ {w757880, 1}) (Finset.univ.image hh)
      have := Finset.card_union_le (w383021 ∪ w851666 ∪ w732818) {w757880, 1}
      have := Finset.card_union_le (w383021 ∪ w851666) w732818
      have := Finset.card_union_le w383021 w851666
      omega
    exact (w751676 w140745 hUc).trans w564293
  ·
    intro f'
    have hf := w178901 f'
    generalize Φ f' = f at hf ⊢
    have w606468 : 2 * g + 1 ≤ G' (g + k) := by omega
    have w732275 : (1 : ℝ) ≤ G' (g + k) := by exact_mod_cast (by omega : 1 ≤ G' (g + k))
    have w116429 : ∀ {a : ℝ}, a ≤ H → a ≤ (G' (g + k) : ℝ) * (1 + H) := fun ha => w310574 ha w152520 w732275
    simp only [w849675, Finset.mem_union] at hf
    rcases hf with ((hf | hf) | hf) | hf
    ·
      obtain ⟨⟨f₀, m⟩, hfm, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hf₀, hm⟩ := Finset.mem_product.1 hfm
      rw [Finset.mem_range] at hm
      have w839725 : g ≤ G g := (hlt g).le
      have w417284 : (1 : ℝ) ≤ G g := by exact_mod_cast (by have := hlt g; omega : 1 ≤ G g)
      have w795580 : w027929 P₀ (G g) := ⟨w712974.degree.1.trans w839725, fun i => (w712974.degree.2 i).trans w839725⟩
      have w774704 : v319926 P₀ ≤ G g * (1 + H) := w310574 (w712974.height_le.trans hH) w152520 w417284
      have hR := w065240 hInv F K P₀ 𝓑.t y f₀ 𝓑.D (G g) (G g * (1 + H)) w712974.model 𝓑.w308399 w795580 w774704
        (w250504 f₀ hf₀) m
      simp only at hR
      set R : ℕ := w627449^[4] (G g + 1) with w726349
      have hm' : m + 1 ≤ 4 * D₁ + 1 := by rw [hL] at hm; omega
      have w347809 : R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) := w643057
      have w240261 : R * (m + 1) ≤ G' (g + k) := by
        calc R * (m + 1) ≤ R * (4 * D₁ + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hm'
          _ ≤ R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := w347809
      exact w645148 hR w240261 (w786339 w152520 hm' w347809)
    ·
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
      have w702812 : ht c ≤ H ⊔ (g : ℝ) := by
        rcases Finset.mem_union.1 hc with hc | hc
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact le_sup_of_le_left ((hq b).2.2 𝓑.t (Or.inl rfl)).2
        · obtain ⟨e', w681963, rfl⟩ := Finset.mem_image.1 hc
          rw [Finset.mem_range] at w681963
          refine le_sup_of_le_right ((w455583 e').trans ?_)
          exact_mod_cast (by omega : e' ≤ g)
      refine w645148 (w856653 𝓑.t y c w702812) (by omega) ?_
      refine sup_le (w116429 le_rfl) ?_
      exact w924539 (by exact_mod_cast (by omega : g ≤ G' (g + k))) (Nat.cast_nonneg _) w152520
    ·
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      have h1 := w471496 w152520 (w771365.basis a.1).2 (a.2 : ℕ)
      have w158765 : (a.2 : ℕ) ≤ g := by
        have := a.2.2; have := w712974.w119525 a.1; omega
      exact w645148 h1 (by omega) (w116429 le_rfl)
    ·
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hf
      have hβ := hFH F K 𝓑 P₀ y g H q w369169 w488112 w771365 hq w851784 w815141 e₀ he₀ D β
      refine w645148 (w704601 𝓑.t y _ hβ) (Nat.zero_le _) ?_
      have w378007 : G (g + D) ≤ G' (g + k) := (w864562.1 (by omega : g + D ≤ g + D₁)).trans (by omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w378007) (by linarith)
  · exact w600285.trans w553107
  · intro f hf
    refine ⟨w361728 f ?_, w645148 (w250504 f hf) w553107 ?_⟩
    · simp only [w849675, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, 0), Finset.mem_product.2
        ⟨hf, Finset.mem_range.2 (Nat.succ_pos _)⟩, rfl⟩)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast w553107) (by linarith)
  ·
    have w695086 : w450958 := w133370
    have w732275 : 1 ≤ G' (g + k) := by omega
    have w255519 : D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) := w529457
    set W : M × Fin w798893.card → P.L := fun p => P.x (.inr p.1) (Φ p.2) with w591657
    have hW : ∀ i f (hf : f ∈ w798893), W (i, w798893.equivFin ⟨f, hf⟩) = P.x (.inr i) f := fun i f hf => by
      simp [w591657, hΦ]
    have hinj : ∀ i, Function.Injective (P.x (.inr i)) := fun i => (P.x (.inr i)).toRingHom.injective
    have w329077 : ∀ i f (hf : f ∈ w798893), f ≠ 0 → P.x (.inr i) f ≠ 0 ∧
        w913216 (G' (g + k)) W (P.x (.inr i) f) := fun i f hf w029106 => by
      refine ⟨(map_ne_zero_iff _ (hinj i)).2 w029106, ?_⟩
      have h := w675555 W (MvPolynomial.X (i, w798893.equivFin ⟨f, hf⟩))
        ((w695086 _ Empty 1 0 0 0).2.2.1 (i, w798893.equivFin ⟨f, hf⟩))
      rw [MvPolynomial.aeval_X, hW] at h
      exact w811623 h w732275
    have w846707 : 𝓑.t - algebraMap F K 0 ∈ w798893 := by
      simp only [w849675, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨0, w332429, rfl⟩)))
    intro u hu
    simp only [h𝒰, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((((hu | hu) | hu) | hu | hu) | hu)
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      obtain ⟨hf, w029106⟩ := Finset.mem_filter.1 hf
      exact w329077 i f (by simp only [w849675, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hf))) w029106
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      refine w329077 i f (by simp only [w849675, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hf))) ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      refine sub_ne_zero.2 fun h => 𝓑.transcendental ?_
      rw [h]; exact isAlgebraic_algebraMap c
    · obtain ⟨⟨i, l⟩, w425870, rfl⟩ := Finset.mem_image.1 hu
      have w085019 : i ≠ l := (Finset.mem_filter.1 w425870).2
      refine ⟨w990838 w378007 𝓑 P (fun h => w085019 (Sum.inr_injective h)), ?_⟩
      have hb := (w695086 (M × Fin w798893.card) Empty 1 1 (MvPolynomial.X (i, w798893.equivFin ⟨_, w846707⟩))
        (-MvPolynomial.X (l, w798893.equivFin ⟨_, w846707⟩))).2.2.2.2.2.1 ((w695086 _ Empty 1 0 0 0).2.2.1 _)
        ((w695086 _ Empty 1 1 (MvPolynomial.X (l, w798893.equivFin ⟨_, w846707⟩)) 0).2.2.2.2.1
          ((w695086 _ Empty 1 0 0 0).2.2.1 _))
      have h := w811623 (w675555 W _ hb) (by omega : 1 + 1 ≤ G' (g + k))
      rw [map_add, map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hW, hW, ← sub_eq_add_neg,
        map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero, sub_zero, sub_zero] at h
      exact h
    · rw [hu]
      refine ⟨w210307 w378007 w875129 𝓑 P j, ?_⟩
      have hs : ∀ b, 𝓑.s b ∈ w798893 := fun b => by simp [w849675]
      have hb := (w695086 (M × Fin w798893.card) 𝓑.v185394 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun b c => MvPolynomial.X (j c, w798893.equivFin ⟨_, hs b⟩))
        (fun b c => (w695086 _ Empty 1 0 0 0).2.2.1 _)
      have h := w811623 (g' := G' (g + k)) (w675555 W _ hb) (by
        have : Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) ≤ g * (g + 1) := by
          rw [add_comm 1]; exact Nat.mul_le_mul w349006 (by omega)
        omega)
      have he : (Matrix.of fun b c => MvPolynomial.X (j c, w798893.equivFin ⟨_, hs b⟩)).map
          (MvPolynomial.aeval (R := ℤ) W) = Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b) := by
        ext b c; simp [hW]
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he] at h
      exact h
    · rw [hu]
      refine ⟨one_ne_zero, ?_⟩
      have hb := (w695086 (M × Fin w798893.card) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      have h := w811623 (g' := G' (g + k)) (w675555 W _ hb) (Nat.zero_le _)
      simpa using h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ (hinj i)).2 hφ), ?_⟩
      obtain ⟨a₀⟩ := hIdx
      have hs : ∀ b, 𝓑.s b ∈ w798893 := fun b => by simp [w849675]
      have w672386 : ∀ β ∈ w810378.support, algebraMap F K (w810378.coeff β) ∈ w798893 := fun β hβ => by
        simp only [w849675, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨β, hβ, rfl⟩)
      let w462661 : (𝓑.v185394 →₀ ℕ) → M × Fin w798893.card := fun β =>
        if h : β ∈ w810378.support then (i, w798893.equivFin ⟨_, w672386 β h⟩) else (i, w798893.equivFin ⟨_, hs a₀⟩)
      have h := w157086 w695086 (P.x (.inr i)) 𝓑.s w810378 w725063 W (fun a => (i, w798893.equivFin ⟨_, hs a⟩)) w462661
        (fun a => hW i _ _) (fun β hβ => by simp only [w462661, dif_pos hβ]; exact hW i _ _) p
      refine w811623 h ?_
      have hp1 : p ≤ D₁.factorial ^ 2 := Nat.div_le_self _ _
      have w750152 : D ^ 2 ≤ D₁ ^ 2 := Nat.pow_le_pow_left w781160 2
      have w462571 : (D ^ 2 + 1) ^ Fintype.card 𝓑.v185394 ≤ (D₁ ^ 2 + 1) ^ g :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) w349006)
      have hcd : Fintype.card 𝓑.v185394 * D ^ 2 ≤ g * D₁ ^ 2 := Nat.mul_le_mul w349006 w750152
      calc p * (1 + Fintype.card 𝓑.v185394 * D ^ 2 + (D ^ 2 + 1) ^ Fintype.card 𝓑.v185394)
          ≤ D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ G' (g + k) := by omega
  ·
    intro i u hu
    simp only [w943557, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hu
    rcases hu with ⟨⟨f, m⟩, ⟨⟨hf, hm⟩, hm1⟩, rfl⟩ | ⟨f, hf, rfl⟩
    · have hm0 : 𝓑.D^[m] f ≠ 0 := fun h0 => hm1 (by rw [Function.iterate_succ_apply', h0, map_zero])
      have hmem : ∀ m', m' ≤ L → 𝓑.D^[m'] f ≠ 0 → P.x (.inr i) (𝓑.D^[m'] f) ∈ 𝒰 := fun m' hm' h0 => by
        have w660186 : (i, 𝓑.D^[m'] f) ∈ (Finset.univ ×ˢ w721892.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m'), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, h0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, w660186, rfl⟩))))
      refine ⟨hmem m hm.le hm0, ?_, w438349 P _ _⟩
      simp only [P.w981607, ↓reduceIte]
      rw [← Function.iterate_succ_apply' 𝓑.D m f]
      exact hmem (m + 1) hm hm1
    · have w315701 : P.x (.inr i) f ∈ 𝒰 := by
        have w660186 : (i, f) ∈ (Finset.univ ×ˢ w879484) := Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, w660186, rfl⟩))))
      refine ⟨w315701, ?_, w438349 P _ _⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [P.w981607, ↓reduceIte, map_sub, 𝓑.w308399, Derivation.map_algebraMap, sub_zero, map_one]
      simp [h𝒰]
  · intro i; simp [h𝒰]
  · exact w858269
  ·
    intro x z hx hz hU
    haveI : Nonempty M := ⟨j (Classical.arbitrary _)⟩
    have w651784 : ∀ i, ∀ f ∈ w798893, f ∈ (x i).1 := fun i f hf => by
      obtain ⟨f', rfl⟩ := w361728 f hf; exact (hx i).2.2 f'
    have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a =>
      w651784 i _ (by simp [w849675])
    have hstab : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1 := fun i => (hx i).2.1.1
    have w135205 : ∀ i f, f ∈ (x i).1 → P.x (.inr i) f ∈ 𝒰 → v080867 (x i) f ≠ 0 := fun i f hf hu => by
      have h := hz.mem (.inr i) f hf
      simp only [Sum.elim_inr] at h
      rw [← h.2]; exact hU _ hu
    have w557112 : (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0 := by
      have hm : ∀ b c, (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)) b c ∈ z.A := fun b c => by
        have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
        simp only [Sum.elim_inr] at h
        exact h.1
      have hd := hU w757880 (by simp [h𝒰])
      rw [w953043, (w722807 z _ hm).2] at hd
      convert hd using 2
      ext b c
      have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
      simp only [Sum.elim_inr] at h
      simp [h.2]
    have w236920 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ), (∀ i, ∀ f ∈ Γ, w (v080867 (x i) f) ≤ ν) →
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) → (∀ i, 0 < μ i) →
        ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (v080867 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
          v080867 (x i) (𝓑.D^[m] f) ≠ 0 ∧
            w (v080867 (x i) (𝓑.D^[m + 1] f) / v080867 (x i) (𝓑.D^[m] f)) ≤ μ i := by
      intro w μ ν hΛ w934004 hμ i f hf
      have w162464 : ∀ m ≤ L, 𝓑.D^[m] f ∈ w798893 := fun m hm => by
        simp only [w849675, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_product.2
          ⟨hf, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩, rfl⟩)))
      refine ⟨w651784 i f (by simpa using w162464 0 (Nat.zero_le _)), hΛ i f hf, fun m hm hm0 => ?_⟩
      have hmem : 𝓑.D^[m] f ∈ (x i).1 := w651784 i _ (w162464 m hm.le)
      have w721042 : P.x (.inr i) (𝓑.D^[m] f) ∈ 𝒰 := by
        have w660186 : (i, 𝓑.D^[m] f) ∈ (Finset.univ ×ˢ w721892.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, hm0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, w660186, rfl⟩))))
      have w713276 : v080867 (x i) (𝓑.D^[m] f) ≠ 0 := w135205 i _ hmem w721042
      refine ⟨w713276, ?_⟩
      by_cases h1 : 𝓑.D^[m + 1] f = 0
      · have : v080867 (x i) (𝓑.D^[m + 1] f) = 0 := by
          rw [h1]
          have h0 := ((w497603 F K).1 (x i)).choose_spec.2.1 0
          simpa using h0
        rw [this, zero_div, map_zero]; exact (hμ i).le
      · have hu : P.x (.inr i) (𝓑.D^[m] f) ∈ Ξ i := by
          simp only [w943557, Finset.mem_union]
          exact Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hf, Finset.mem_range.2 hm⟩, h1⟩, rfl⟩)
        have := w934004 i _ hu
        rwa [w979007 hz i hmem (hstab i _ hmem) w713276, ← Function.iterate_succ_apply' 𝓑.D m f] at this
    have w313712 : ∀ i, v080867 (x i) 1 = 1 := fun i => by
      have h1 := ((w497603 F K).1 (x i)).choose_spec.2.1 1
      simpa using h1
    have hTs : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        ∀ i (c : F), c ∈ cs → v080867 (x i) 𝓑.t ≠ c ∧ w (v080867 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ w934004 i c hc
      have w920028 : 𝓑.t - algebraMap F K c ∈ w879484 := Finset.mem_image.2 ⟨c, hc, rfl⟩
      have hmem : 𝓑.t - algebraMap F K c ∈ (x i).1 := w651784 i _ (by
        simp only [w849675, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr w920028)))
      have w504133 : v080867 (x i) (𝓑.t - algebraMap F K c) = v080867 (x i) 𝓑.t - c := by
        obtain ⟨ψ, hψ, hc', -⟩ := (w497603 F K).1 (x i)
        have ht : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have w672386 : algebraMap F K c ∈ (x i).1 := (x i).2.1 c
        have e := hψ (⟨_, ht⟩ - ⟨_, w672386⟩)
        rw [map_sub, hψ, hψ, hc'] at e
        exact e.symm
      have w315701 : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ 𝒰 := by
        have w660186 : (i, 𝓑.t - algebraMap F K c) ∈ (Finset.univ ×ˢ w879484) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, w920028⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, w660186, rfl⟩))))
      have w713276 := w135205 i _ hmem w315701
      have hne' := w713276
      rw [w504133] at hne'
      refine ⟨sub_ne_zero.1 hne', ?_⟩
      have hu : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ Ξ i := by
        simp only [w943557, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨_, w920028, rfl⟩)
      have hb := w934004 i _ hu
      have hD1 : 𝓑.D (𝓑.t - algebraMap F K c) = 1 := by
        rw [map_sub, 𝓑.w308399, Derivation.map_algebraMap, sub_zero]
      rw [w979007 hz i hmem (hstab i _ hmem) w713276, w504133, hD1, w313712, one_div] at hb
      exact hb
    have w328951 : ∀ b, v080867 (q b) 𝓑.t ∈ cs := fun b =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    have w937442 : ∀ e ≤ Fintype.card 𝓑.v185394, ((e : ℕ) : F) ∈ cs := fun e he =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (Nat.lt_succ_of_le he), rfl⟩)
    have w773629 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) →
        ∀ i (c : F), (∃ l ≠ i, c = v080867 (x l) 𝓑.t) ∨ (∃ j, c = v080867 (q j) 𝓑.t) ∨
          (∃ e ≤ Fintype.card 𝓑.v185394, c = (e : ℕ)) → v080867 (x i) 𝓑.t ≠ c ∧ w (v080867 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ w934004 hd i c hc
      rcases hc with ⟨l, hl, rfl⟩ | ⟨b, rfl⟩ | ⟨e, he, rfl⟩
      · have hti : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have w326185 : 𝓑.t ∈ (x l).1 := ((hx l).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have h1 := hz.mem (.inr i) _ hti
        have h2 := hz.mem (.inr l) _ w326185
        simp only [Sum.elim_inr] at h1 h2
        have hsub : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = v080867 (x i) 𝓑.t - v080867 (x l) 𝓑.t := by
          rw [v701206 z h1.1 h2.1, h1.2, h2.2]
        have w015004 : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ 𝒰 := by
          have w660186 : (i, l) ∈ (Finset.univ : Finset (M × M)).filter fun w281353 => w281353.1 ≠ w281353.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hl h.symm⟩
          simp only [h𝒰, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, w660186, rfl⟩)))
        have w713276 := hU _ w015004
        rw [hsub] at w713276
        refine ⟨sub_ne_zero.1 w713276, ?_⟩
        have := hd i l hl
        rwa [hsub] at this
      · exact hTs w μ w934004 i _ (w328951 b)
      · exact hTs w μ w934004 i _ (w937442 e he)
    obtain ⟨c, m, e, w123168, hb⟩ := w253270 hPG w189319 w919633 w497603 hPow w707638 w094850 w762939 w241891 G w864562.1 w655704 𝓑 y H
      q w369169 w488112 Γ g k k' D₀ D₁ g'' w900349 w812023 le_rfl w980864 w655933 w384468 hg1 hg2 le_rfl M P j hM hMg x z
      (fun i => (hx i).2.1) hz hsx w557112
    have w636087 : 1 ≤ w900349 := Nat.one_le_iff_ne_zero.2 (by have := hlt g''; omega)
    have w854536 : L.factorial ∣ N := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    refine ⟨c, m, e, w123168, fun w μ hw hμ => ⟨fun ν hν _ hΛ w934004 => ⟨fun i => ?_, fun hd a i => ?_⟩,
      fun hna hS1 hN1 w619250 => ⟨fun i => ?_, ?_⟩⟩⟩
    ·
      obtain ⟨θ, w663229, w258792, w671225, w467238⟩ := w189319 F w L w900349 hw
      have w256002 : Fintype.card Unit ≤ g := by
        have := Fintype.card_pos (α := 𝓑.v185394); simp; omega
      obtain ⟨S, hS, w707311⟩ := w500588 hPG w919633 w497603 hPow w707638 w094850 w762939 G w864562.1 𝓑 q w369169 w488112 Γ g k' D₀ D₁
        w812023 le_rfl w980864 Unit (fun _ => x i) w256002 (fun _ => hstab i) w (fun _ => μ i) ν θ
        (fun _ => hμ i) hν w663229 w258792 w671225 (fun _ => w236920 w μ ν hΛ w934004 hμ i) (by
          intro u c hc
          rcases hc with ⟨l, hl, -⟩ | ⟨b, rfl⟩ | ⟨e', w681963, rfl⟩
          · exact absurd (Subsingleton.elim l u) hl
          · exact hTs w μ w934004 i _ (w328951 b)
          · exact hTs w μ w934004 i _ (w937442 e' w681963))
      have w784682 := w746978 w S (μ i) ν θ (fun α ρ l a => hS α ρ l a) w725063
        (fun a => v080867 (x i) (𝓑.s a)) (w707311 _ w957560)
      have w920957 : ∀ a, z.val (v821038 P (.inr i) a) = v080867 (x i) (𝓑.s a) := fun a => by
        have h := hz.mem (.inr i) _ (hsx i a)
        simp only [Sum.elim_inr] at h
        exact h.2
      have w107972 : z.val (hh i) = MvPolynomial.aeval (fun a => v080867 (x i) (𝓑.s a)) w810378 ^ p := by
        simp only [w502788]
        rw [w323046 w497603 hz i (hsx i) w810378 p]
        simp_rw [w920957]
      rw [w107972, map_pow]
      rw [map_pow, w105227] at w784682
      have w567970 : θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) ≤ θ ^ w900349 :=
        pow_le_pow_right₀ w663229 (hg2.trans (hlt g'').le)
      have hρ : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) ≤ ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
      have hν' : ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hν hρ
      have w592289 : 0 ≤ μ i ^ (D₁.factorial ^ 2) := pow_nonneg (hμ i).le _
      have w054308 : 0 ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := w784682
        _ ≤ (max 1 (w (N : F)) * max 1 (w (N : F)⁻¹)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) := by
            gcongr
            · exact w567970.trans (by simpa [hN] using w467238)
    · exact (hb w μ hw hμ).1 ν hν (w236920 w μ ν hΛ w934004 hμ) (w773629 w μ w934004 hd) a i
    ·
      have w831488 : w (L.factorial : F) = 1 := w800599 w hna w854536 hN1
      have hc1 : ∀ β, w (w810378.coeff β) ≤ 1 := fun β =>
        w007513 w L hna hS1 w831488 e₀ he₀ D β (by rw [hL]; omega)
      have := w092916 w497603 hz i (hsx i) w hna w725063 hc1 (hμ i).le (w619250 i) p
      rwa [w105227] at this
    · have w831488 : w (L.factorial : F) = 1 := w800599 w hna w854536 hN1
      exact (hb w μ hw hμ).2 hna (fun e' w681963 D' β hD' => w007513 w L hna hS1 w831488 e' w681963 D' β (by rw [hL]; omega))
        w619250

end w387988.w897473
