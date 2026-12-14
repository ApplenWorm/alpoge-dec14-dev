module
public import P.M12419

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061 w387988.w233111

private lemma w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w694040 {k : Type} [Field k] {P : k[X][X]} {g₁ g₂ : ℕ} (h : w027929 P g₁)
    (hg : g₁ ≤ g₂) : w027929 P g₂ :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private lemma w645148 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g₁ g₂ : ℕ} {H : ℝ} (h : v208099 F t y g₁ H f) (hg : g₁ ≤ g₂) : v208099 F t y g₂ H f := by
  obtain ⟨A, B, hB, hA, w259668, h1, h2, h3⟩ := h
  exact ⟨A, B, hB, w694040 hA hg, w259668.trans hg, h1, h2, h3⟩

private lemma w920146 {k F L M : Type} [Field k] [Field F] [NumberField F] [Field L]
    [Algebra k L] [Fintype M] {D : M → Derivation k L L} {z : v294081 L F} {S : Finset L}
    {Ξ : M → Finset L} {E E' : ℝ}
    (h : v721114 D z S Ξ E) (hE : E ≤ E') : v721114 D z S Ξ E' :=
  fun a b ha hb hw => (h a b ha hb hw).trans hE

private lemma w866491 {G : ℕ → ℕ} (w482950 : w648276) (hG : w767388 G) (g n : ℕ) :
    G^[40] g ≤ G^[99] g ∧ 2 * G^[40] g ≤ G^[99] g ∧
      G^[40] (g + G^[40] g + n) + G^[40] g ≤ G^[99] (g + n) := by
  obtain ⟨-, -, -, hmono, w252694, -⟩ := w482950 G hG
  have hsum : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b :=
    fun i b x y hx hy => (w252694 i b x y hx hy).1
  refine ⟨hmono 40 99 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc 2 * G^[40] g = G^[40] g + G^[40] g := by ring
      _ ≤ G^[41] g := hsum 40 g _ _ le_rfl le_rfl
      _ ≤ G^[99] g := hmono 41 99 g g (by norm_num) le_rfl
  · have hb : g + n ≤ G^[40] (g + n) := hmono 0 40 (g + n) (g + n) (by norm_num) le_rfl
    have hgb : G^[40] g ≤ G^[40] (g + n) := hmono 40 40 g (g + n) le_rfl (by omega)
    have h1 : g + G^[40] g + n ≤ G^[41] (g + n) := by
      have : g + n + G^[40] g ≤ G^[41] (g + n) := hsum 40 (g + n) (g + n) (G^[40] g) hb hgb
      omega
    have h2 : G^[40] (g + G^[40] g + n) ≤ G^[81] (g + n) := by
      rw [show 81 = 40 + 41 from rfl, Function.iterate_add_apply]
      exact hmono 40 40 _ _ le_rfl h1
    have h3 : G^[40] g ≤ G^[81] (g + n) := hmono 40 81 g (g + n) (by norm_num) (by omega)
    exact (hsum 81 (g + n) _ _ h2 h3).trans (hmono 82 99 (g + n) (g + n) (by norm_num) le_rfl)

private lemma w894546 {α : Type} {T B : Set α} {a b c : ℕ} (hT : (a : ℕ∞) < T.encard)
    (hB : B.encard ≤ b) (h : c + b ≤ a) : (c : ℕ∞) < (T \ B).encard := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have : T.encard ≤ (a : ℕ∞) :=
    calc T.encard ≤ (T \ B).encard + B.encard := Set.encard_le_encard_sdiff_add_encard T B
      _ ≤ c + b := add_le_add hc hB
      _ = ((c + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ a := by exact_mod_cast h
  exact absurd hT (not_lt.mpr this)

private lemma w963069 {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [NumberField F]
    (c : ι → F) (p : κ → F) (a b : ℕ) (gp X e : ℝ) (hgp : 0 < gp) (hX : 0 ≤ X) (hab : 2 * a ≤ b)
    (hc : ∑ j, ht (c j) ≤ a * X) (hp : ∑ l, ht (p l) ≤ a * X) :
    ((1 / gp) * (∑ j, Height.logHeight₁ (c j) + ∑ l, Height.logHeight₁ (p l)) + e) / finrank ℚ F ≤
      b * X / gp + max 0 e := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have w579870 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have w463900 : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    unfold ht
    field_simp
  simp only [w463900, ← Finset.mul_sum]
  have key : ((1 / gp) * (finrank ℚ F * ∑ j, ht (c j) + finrank ℚ F * ∑ l, ht (p l)) + e) /
      finrank ℚ F = (∑ j, ht (c j) + ∑ l, ht (p l)) / gp + e / finrank ℚ F := by
    field_simp
  rw [key]
  have hsum : ∑ j, ht (c j) + ∑ l, ht (p l) ≤ b * X :=
    calc ∑ j, ht (c j) + ∑ l, ht (p l) ≤ (2 * a : ℕ) * X := by push_cast; linarith
      _ ≤ b * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hX
  refine add_le_add (div_le_div_of_nonneg_right hsum hgp.le) ?_
  rcases le_total 0 e with he | he
  · exact (div_le_self he hd).trans (le_max_right _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg he (by linarith)).trans (le_max_left _ _)

theorem w046014 : w785490 := by
  intro w482950 w629779 w481078 w815617 w059054 w344702 w403742 w004449 w477939 G G' w922230 w333706
  obtain ⟨hG, hGG'⟩ := w922230
  have hBS := w059054 w403742 w482950 w477939 w815617 G hG w333706
  have w146135 := w344702 w403742 w482950 G hG w333706
  have w830395 := w481078 w629779
  intro N Q err w768197 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T w245098 w378312 w795580 w774704 hq
    w227511 hΦ h𝒰 hS hg' hQ hT
  obtain ⟨Z, ν, _, _, _, ρ, c, co, 𝒲, B, hcard, hρ, hSc, w754809, w132138, w222601, w314780, hB, w317217⟩ :=
    hBS F K P₀ t y D g H A M φ P q Φ 𝒰 S w245098 w378312 w795580 w774704 w227511 hΦ h𝒰 hS
  obtain ⟨w560937, h2, w725415⟩ := w866491 w482950 hG g (N g')
  have w135015 : G^[40] g ≤ g' := w560937.trans ((hGG' g).trans hg')
  set T' : Set ((M ⊕ ν → F) × (M → M ⊕ ν → F)) := {w165243 | ∃ (x : M → v566686 F K) (z : v294081 P.L F),
    (∀ i, x i ∈ T ∧ x i ∉ B) ∧ w112320 P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧
      w768047 ρ c w165243.1 w165243.2 ∧ (∀ i, w165243.1 (.inl i) = v080867 (x i) t) ∧
      (∀ u ∈ 𝒰, w165243.1 (.inr (co u)) = z.val u ∧
        ∀ s, w165243.2 s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
      ∑ l, ht (w165243.1 l) ≤ G^[40] g * (1 + H + ∑ i, (ht (v080867 (x i) t) + ht (v080867 (x i) y)))}
  have w167755 : v527894 (N g') T' := by
    intro R w221876 w914978
    have w703352 : (G^[40] (g + G^[40] g + N g') : ℕ∞) < (T \ B).encard :=
      w894546 hT w314780 (w725415.trans (hGG' _))
    obtain ⟨x, w254762, w432366, hxR⟩ := w146135 F K P₀ t y D (g + G^[40] g) (N g') H A M φ P Φ 𝒲 R (T \ B) w245098
      (w694040 w795580 (Nat.le_add_right _ _)) (by omega)
      (fun f => w645148 (hΦ f) (Nat.le_add_right _ _))
      (fun O hO => ⟨(hB O hO.2).1, (hB O hO.2).2.2.1⟩)
      (fun h hh => ⟨(w222601 h hh).1.trans (Nat.le_add_left _ _), (w222601 h hh).2⟩) w221876 w914978 w703352
    have hstab : ∀ j, ∀ f ∈ (Sum.elim q x j).1, D f ∈ (Sum.elim q x j).1 := by
      rintro (j | i) f hf
      · exact hq j f hf
      · exact (hB (x i) (w254762 i).2).2.2.2 f hf
    obtain ⟨z, hz⟩ := w004449 F K D (A ⊕ M) P (Sum.elim q x) hstab
    obtain ⟨w250494, p, v, hV, w167635, w715973, w803917⟩ := w317217 x z (fun i => (w254762 i).2) hz w432366
    refine ⟨(p, v), ⟨x, z, fun i => ⟨(w254762 i).1, (w254762 i).2⟩, hz, w250494, hV, w167635, w715973, w803917⟩, ?_⟩
    have hpx : (p ∘ Sum.inl) = fun i => v080867 (x i) t := funext w167635
    change MvPolynomial.eval (p ∘ Sum.inl) R ≠ 0
    rw [hpx]
    exact hxR
  obtain ⟨⟨p, v⟩, w395048, w740289⟩ := w768197 g' Z M ν ρ (hcard.trans w135015)
    (fun i => (w477939 (Z ⊕ M ⊕ ν) Empty (G^[40] g) g' (ρ i) 0).1 w135015 (hρ i)) F hQ c T'
    (fun w165243 w710571 => by obtain ⟨x, z, -, -, -, hV, -⟩ := w710571; exact hV) w167755
  obtain ⟨x, z, w826978, hz, w250494, -, w167635, w715973, w803917⟩ := w395048
  refine ⟨x, z, fun i => ⟨(w826978 i).1, (hB _ (w826978 i).2).2.2.1, (hB _ (w826978 i).2).2.2.2⟩, hz,
    fun u hu => (w250494 u hu).2, ?_⟩
  intro Ξ w075152 w943557
  have hU : ∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
      ∀ s, (P.pd ∘ Sum.inr) s u ∈ z.A ∧ v s (.inr (co u)) = z.val ((P.pd ∘ Sum.inr) s u) :=
    fun u hu => ⟨(w250494 u hu).1, hz.inv u (w250494 u hu).1 (w250494 u hu).2, (w250494 u hu).2, (w715973 u hu).1,
      fun s => ⟨hz.w050415 (.inr s) u (w250494 u hu).1, (w715973 u hu).2 s⟩⟩
  have w773264 : ∀ b ∈ S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩,
      z.val b ≠ 0 ∧ ∃ j, c j = z.val b := by
    intro b hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hb
    change z.val (algebraMap F P.L c₀) ≠ 0 ∧ ∃ j, c j = z.val (algebraMap F P.L c₀)
    rw [(hz.const c₀).2]
    exact ⟨(hS c₀ hc₀).1, hSc c₀ hc₀⟩
  have hH : 0 ≤ H :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _).trans w774704
  have hX : 0 ≤ ∑ i, (ht (v080867 (x i) t) + ht (v080867 (x i) y)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (w552000 _) (w552000 _)
  refine w920146
    (w830395 F F P.L Z M ν (P.pd ∘ Sum.inr) z 𝒰 co _ Ξ c p v _ hU w773264 w075152 w943557 w740289) ?_
  refine w963069 c p (G^[40] g) (G' g) _ _ _ (by positivity) (by linarith) (h2.trans (hGG' g))
    (w754809.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) w803917

end w387988.w897473
