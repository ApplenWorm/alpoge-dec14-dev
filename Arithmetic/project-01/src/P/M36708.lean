module
public import P.M75195
public import P.M61633
public import P.M06601
public import P.M64972

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494 NumberField Polynomial IntermediateField w886946
open scoped NNReal ENNReal
theorem w886946.w195024 (hk : w997902) (w188932 : w603376) (w169809 : w727860) (w497603 : w189488)
    (w887421 : w575404) (w883164 : w449797) (w190408 : w911378) (hAdd : w612747) [Algebra w687479 ℂ]
    {K : w186652} [NumberField K] {A : w864268 K} {L : w186652} [NumberField L] {W ι : Type} [AddCommGroup W]
    [Fintype ι] {G δ n : ℕ} (𝒞 : v748001 A L W ι G δ n) {g : ℕ} {φ : A.v777681} {x : Fin g → A.v777681}
    {F : Type} [Field F] [Algebra w687479 F] {ψ : A.v777681 →+* F} {s : w267866}
    (hψ : w475692 (algebraMap K w687479) ψ) (hx : v359387 K x) (hT : w306002 A φ x) (w : Valuation ℂ ℝ≥0)
    (b : W) (χ : A.v777681 →+* ℂ) (E : Fin G → Derivation w687479 ℂ ℂ) (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent w687479 (v456095 𝒞.p 𝒞.f b)) (hχ : w405265 (𝒞.down b) χ)
    (hw : ∀ c, w (algebraMap w687479 ℂ c) = s.v c)
    (hwu : ∀ y, w779523 (v456095 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c)
    (hn : ∀ i, s.v n * w (v455516 𝒞.p 𝒞.f b i) ≤ 1)
    (hE : ∀ i j, E i (v456095 𝒞.p 𝒞.f b j) = if i = j then 1 else 0)
    (v : Valuation F ℝ≥0) (t : ℝ≥0) (hN : w596148 s v (v489398 w687479 (ψ φ) (ψ ∘ x)) t) :
    s.v n ^ (4 * g) * t ≤ Finset.univ.sup fun I : Fin g → Fin G => w (v080867 φ x χ (E ∘ I)) := by
  classical
  set u := v456095 𝒞.p 𝒞.f b with w428303
  obtain ⟨⟨T, ψ', w236722, w365541, w110916⟩, -⟩ := (hk.w151989 F s v g).2 _ t hN
  have hbase : ∀ (M : IntermediateField w687479 ℂ) e, v929462 L e ∈ M := fun M e => M.algebraMap_mem _
  set w808137 : IntermediateField w687479 ℂ := adjoin w687479 (Set.range fun e : ι × ι => 𝒞.p b e.1 / 𝒞.p b e.2) with w287275
  have w658975 : Countable w808137 := w712734 _
  have w768432 : ∀ y ∈ w808137, w779523 u y := w854992 𝒞 hb hu
  have w036012 : ∀ i j, 𝒞.p b i / 𝒞.p b j ∈ w808137 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have w777275 : ∀ i, u i ∈ w808137 := fun i => w036012 _ _
  have w311141 : ∀ y, χ y ∈ w808137 := fun y =>
    ((w887421 K A L W ι G δ n 𝒞).1 w808137.toSubfield w658975 (fun e => hbase w808137 e)).1 b χ hχ (fun i j => w036012 i j) y
  obtain ⟨a, w', w404379, w341152, w680484⟩ := w190408 F s v g T w808137 w w236722 w658975 hw fun y hy => hwu y (w768432 y hy)
  set w576309 : A.v777681 →+* ℂ := (a : F →+* ℂ).comp ψ with w859501
  have w566891 : w576309.comp (algebraMap K A.v777681) = v929462 K := by
    rw [w859501, RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
  obtain ⟨w563048, hPa, -⟩ := (hk.w158682 K ℂ A (v929462 K)).1 w576309 w566891
  set c := b - 𝒞.up w563048 with hc
  have hdc : 𝒞.down c = 𝒞.down b - w563048 := by rw [hc, map_sub, 𝒞.down_up]
  set w708367 : IntermediateField w687479 ℂ := adjoin w687479 (Set.range fun e : ι × ι => 𝒞.p c e.1 / 𝒞.p c e.2) with hBc
  have w956944 : Countable w708367 := w712734 _
  have w480454 : ∀ i j, 𝒞.p c i / 𝒞.p c j ∈ w708367 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have w997464 : ∀ y, w779523 (a ∘ T) (w576309 y) := fun y => w568240 w236722.frame.basis a (ψ y)
  obtain ⟨w220775, w671424⟩ := w353537 hx w576309 w566891
  have w016712 : AlgebraicIndependent w687479 (Sum.elim u (a ∘ T)) := w059969 hu w808137 w777275 w404379
  have w395487 : AlgebraicIndependent w808137 (w576309 ∘ x) :=
    (w169809 (Fin G) (Fin g) u (a ∘ T) w808137 w016712).1 w768432 (Fin g) (w576309 ∘ x) w220775 fun j => w997464 (x j)
  have w014026 : AlgebraicIndependent w687479 (Sum.elim u (w576309 ∘ x)) := w059969 hu w808137 w777275 w395487
  have w775088 : ∀ (t : Fin g → ℂ), (∀ y, w779523 t (w576309 y)) →
      ∀ i, IsAlgebraic (adjoin w708367 (Set.range t)) (u i) := by
    intro t ht i
    have w787660 := (w887421 K A L W ι G δ n 𝒞).1 (w824179 w708367 t) (w525509 w708367 t)
      fun e => w535945 t (hbase w708367 e)
    have w974735 : v801307 𝒞.p (w824179 w708367 t) (𝒞.up w563048) :=
      w787660.2.1 w563048 w576309 hPa fun y => w305135 w708367 (ht y)
    have hcM : v801307 𝒞.p (w824179 w708367 t) c := fun i j => w535945 t (w480454 i j)
    have w774095 : v801307 𝒞.p (w824179 w708367 t) b := by
      have h := w787660.2.2 _ _ w974735 (w787660.2.2 _ _ (w787660.2.2 _ _ hcM hcM) hcM)
      rwa [show 𝒞.up w563048 - ((c - c) - c) = b by rw [hc]; abel] at h
    exact w223961.1 (w774095 _ _)
  have hdim : ∀ z : Option (Fin G) → w708367, ¬AlgebraicIndependent w687479 z := w883164 W ι 𝒞.p G c 𝒞.dependent
  have w106533 : AlgebraicIndependent w708367 (a ∘ T) := (w169809 (Fin G) (Fin g) u (a ∘ T) w708367 w016712).2 hdim (w775088 _ w997464)
  have w886303 : AlgebraicIndependent w708367 (w576309 ∘ x) :=
    (w169809 (Fin G) (Fin g) u (w576309 ∘ x) w708367 w014026).2 hdim (w775088 _ w671424)
  have hD : ∀ k : Fin g, ∃ D : Derivation w687479 ℂ ℂ, (∀ y ∈ w708367, D y = 0) ∧
      ∀ j, D ((a ∘ T) j) = if k = j then 1 else 0 := fun k => (w188932 (Fin g) (a ∘ T)).1 w708367 _ w106533
  choose D w058356 w432260 using hD
  obtain ⟨w114788, w903800, w624227⟩ := hT.1 w563048 w576309 hPa
  have w364759 : w114788.comp (algebraMap K A.v777681) = v929462 K := ((hk.w158682 K ℂ A (v929462 K)).2.1 _ _ w903800).1
  have w055040 : ∀ y, w779523 (a ∘ T) (w114788 y) := fun y => w355113.1 <|
    (adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact w355113.2 (w997464 z))) (w624227 y)
  have w968958 : AlgebraicIndependent w808137 (w114788 ∘ x) := (w169809 (Fin G) (Fin g) u (a ∘ T) w808137 w016712).1 w768432 (Fin g) (w114788 ∘ x)
    (w353537 hx w114788 w364759).1 fun j => w055040 (x j)
  obtain ⟨w679713, w745958, -, -⟩ := hT.2 (-w563048) (𝒞.down b) w114788 χ w808137 w903800 hχ w311141 w968958
  have w859286 : w405265 (𝒞.down c) w679713 := by rw [hdc, sub_eq_neg_add]; exact w745958
  have w071338 : ∀ y, w679713 y ∈ w708367 := fun y =>
    ((w887421 K A L W ι G δ n 𝒞).1 w708367.toSubfield w956944 (fun e => hbase w708367 e)).1 c w679713 w859286 (fun i j => w480454 i j) y
  obtain ⟨ζ, hζ, -, w742597⟩ := hT.2 w563048 (𝒞.down c) w576309 w679713 w708367 hPa w859286 w071338 w886303
  have w098454 : ζ = χ := by
    rw [show w563048 + 𝒞.down c = 𝒞.down b by rw [hdc]; abel] at hζ
    exact ((hk.w158682 K ℂ A (v929462 K)).2.1 _ _ hχ).2 ζ hζ
  have w997474 := w742597 D fun k y => w058356 k _ (w071338 y)
  rw [w098454] at w997474
  have w573277 := ((w497603 w687479 F g (ψ φ) (ψ ∘ x) (a : F →+* ℂ) D w' 1).1 fun k e => by simp).1 ψ' T w365541
  have w557112 : v080867 ψ' T (a : F →+* ℂ) D = a ψ' := by
    have h1 : (Matrix.of fun k j => D k (a (T j))) = 1 := by
      ext k j
      simpa [Matrix.one_apply] using w432260 k j
    simp [v080867, h1]
  have w708287 : w' (v080867 φ x χ D) = t := by
    have h : v080867 φ x w576309 D = a ψ' := w573277.trans w557112
    rcases w997474 with h' | h' <;> rw [h', h] <;> simp [w341152, w110916]
  have w401429 : s.v n ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 𝒞.ne)
  have w732569 : w' (n : ℂ) = s.v n := by
    rw [← map_natCast (algebraMap w687479 ℂ) n, w680484 _ (w808137.algebraMap_mem _), hw]
  have h3 : ∀ i, w' n * w' (𝒞.p b i) ≤ w' (𝒞.p b (𝒞.f none)) := by
    intro i
    have hr : 𝒞.p b i = v455516 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := (div_mul_cancel₀ _ hb).symm
    rw [hr, map_mul, ← mul_assoc, w732569, w680484 (v455516 𝒞.p 𝒞.f b i) (w036012 i _)]
    calc s.v n * w (v455516 𝒞.p 𝒞.f b i) * w' (𝒞.p b (𝒞.f none)) ≤ 1 * w' (𝒞.p b (𝒞.f none)) := by
          gcongr; exact hn i
      _ = _ := one_mul _
  set w672824 : Subfield ℂ := (a : F →+* ℂ).fieldRange ⊓ w824179 w808137 (a ∘ T) with w674354
  have w856611 : Countable w672824 := by
    have := w525509 w808137 (a ∘ T)
    exact Function.Injective.countable (f := fun z : w672824 => (⟨z.1, (Subfield.mem_inf.1 z.2).2⟩ : w824179 w808137 (a ∘ T)))
      fun z z' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have w521489 := ((w887421 K A L W ι G δ n 𝒞).1 w672824 w856611 fun e => Subfield.mem_inf.2
    ⟨⟨algebraMap w687479 F (algebraMap L w687479 e), by simp⟩, w535945 _ (hbase w808137 e)⟩).2.1 w563048 w576309 hPa
    fun y => Subfield.mem_inf.2 ⟨⟨ψ y, rfl⟩, w305135 w808137 (w997464 y)⟩
  have hsum : 𝒞.up w563048 + c = b := by rw [hc]; abel
  have w081924 : ∀ k i, w' n ^ 4 * w' (D k (u i)) ≤ 1 := by
    intro k i
    have h := hAdd W ι 𝒞.p n (𝒞.up w563048) c (𝒞.f none) w' (D k) 𝒞.w881236 𝒞.ne (𝒞.w569489 _) (𝒞.w569489 _)
      (fun i j hij => by
        obtain ⟨y, hy⟩ := (Subfield.mem_inf.1 (w521489 i j)).1
        rw [← hy] at hij ⊢
        refine w999561 w236722.frame a w' w341152 (D k) (fun j => ?_) y (by simpa [w341152] using hij)
        rw [show a (T j) = (a ∘ T) j from rfl, w432260 k j]
        split_ifs <;> simp)
      (fun i j => w058356 k _ (w480454 i j)) (by rw [hsum]; exact h3) (𝒞.f (some i))
    rw [hsum] at h
    exact h
  set β : ℝ≥0 := (s.v n ^ 4)⁻¹ with hβ
  have hcc : ∀ k i, w' (D k (u i)) ≤ β := by
    intro k i
    have h := w081924 k i
    rw [w732569] at h
    rw [hβ, NNReal.le_inv_iff_mul_le (pow_ne_zero _ w401429), mul_comm]
    exact h
  have hchain : ∀ k j, D k (χ (x j)) = ∑ i, D k (u i) * E i (χ (x j)) := by
    intro k j
    have h0 := ((w188932 (Fin G) u).2 (D k - ∑ i, D k (u i) • E i) _ (w768432 _ (w311141 (x j)))).1 fun j' => by
      simp [hE, Finset.sum_ite_eq']
    simpa [sub_eq_zero] using h0
  have w434691 := (w497603 K A.v777681 g φ x χ D w' β).2 G E (fun k i => D k (u i)) hcc hchain
  have w091362 : ∀ i y, E i (χ y) ∈ w808137 := fun i y =>
    ((w188932 (Fin G) u).2 (E i) (χ y) (w768432 _ (w311141 y))).2 w808137
      (fun j => ⟨w777275 j, by rw [hE]; split_ifs; exacts [one_mem _, zero_mem _]⟩) (w311141 y)
  have w732510 : ∀ I : Fin g → Fin G, v080867 φ x χ (E ∘ I) ∈ w808137 := by
    intro I
    refine mul_mem (w311141 φ) ?_
    have h : (Matrix.of fun k j => (E ∘ I) k (χ (x j))) =
        (algebraMap w808137 ℂ).mapMatrix (Matrix.of fun k j => (⟨_, w091362 (I k) (x j)⟩ : w808137)) := by
      ext; rfl
    rw [h, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have hsup : (Finset.univ.sup fun I : Fin g → Fin G => w' (v080867 φ x χ (E ∘ I))) =
      Finset.univ.sup fun I : Fin g → Fin G => w (v080867 φ x χ (E ∘ I)) :=
    Finset.sup_congr rfl fun I _ => w680484 _ (w732510 I)
  rw [w708287, hsup] at w434691
  calc s.v n ^ (4 * g) * t ≤ s.v n ^ (4 * g) * (β ^ g * _) := by gcongr
    _ = _ := by rw [← mul_assoc, hβ, inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ w401429), one_mul]

theorem w632877 : w997902 → w603376 → w727860 → w189488 → w575404 → w449797 → w911378 →
    w612747 → v732650 := by
  intro hk w188932 w169809 w497603 w887421 w883164 w190408 hAdd
  unfold v732650 w060863 w423198
  intro _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _ ψ s hψ hx hT w b χ E hb hu hχ hw hwu hn hE
  rw [w922246, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hN => ?_
  exact_mod_cast w886946.w195024 hk w188932 w169809 w497603 w887421 w883164 w190408 hAdd 𝒞 hψ hx hT w b χ E hb hu hχ hw hwu hn hE v t hN

end w439130.w611278.v274497
