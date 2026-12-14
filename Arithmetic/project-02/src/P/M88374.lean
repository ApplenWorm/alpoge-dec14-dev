module
public import P.M12388
public import P.M92646
public import P.M04878
public import P.M06378
public import P.M11379

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial w439130.V.w618655

namespace w146430

theorem w987783 {Φ : Polynomial ℤ} (h : w284851 Φ) {c : ℕ} (hc : c ≠ 0) :
    w284851 (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem w876323 {Φ : Polynomial ℤ} {e e' c : ℕ} (h : w849874 e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    w849874 e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end w146430

theorem w887905 : w146430 := by
  intro w889387 w257914 w460165 G G' w513829 hT w736285 hTS w325820 w755951 w420806 w511750 S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F w161143
      w591794
  classical
  have hG : w767388 G := w513829.1
  have hL : Lift G G' := w513829.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.w534570 g θ := hA.1
  obtain ⟨V₁, hV₁, w053083⟩ := w325820 S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.w736259
  obtain ⟨w215611, e, he, w340674⟩ := w473788.v294081.w940428 S.homogeneous (0 : S.G.v294081 S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, w785262, hfe, hf⟩ := w511750 S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.w535131 w215611 e he w340674
  set w974970 := G g + G g with w164706
  obtain ⟨p, O, hp, hgp, w139292, w710571, w613849, hPl⟩ := w755951 w974970 S.k S.E (V₁ ∪ V₂) (hV₁.v005054 hV₂)
  have w926297 : S.w966096 O := w053083 O fun t ht => w613849 t (Finset.mem_union_left _ ht)
  have w943520 : ∀ t ∈ V₂, t ∈ O := fun t ht => w613849 t (Finset.mem_union_right _ ht)
  set g₃ := G w974970 ^ 2 with w750135
  have w129811 : g ≤ g₃ := by
    have h1 := hG.v269580 g
    have h2 := hG.v269580 w974970
    have h3 : G w974970 ≤ G w974970 ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have w306703 : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left w139292 2
  obtain ⟨V₃, hV₃, w619566⟩ := hTS S g₃ θ (hA.mono w129811)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with w885043
  set w769639 := g + w974970 + G g₃ with w425405
  have hV : w943134 w769639 V := (Ψ.constants.1.v005054 (hV₁.v005054 hV₂)).v005054 hV₃
  obtain ⟨w853242, w767568⟩ := w146430.w478772 (k := S.k) hV
  have := w161143
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨w582108, w433397⟩ := w146430.v647757 F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, w022072, q, w423175, hqp, w117710⟩, w725415⟩ := hPl F₁ w582108
  set d := finrank ℚ S.k * finrank S.k F₁ with w257869
  obtain ⟨Φ₀, w953915, w921434, w946323⟩ := w736285 S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O w926297 q σ w423175
    (hqp.trans (Nat.le_add_left _ _)) w117710
  have w706585 : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have w663476 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have w337015 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    w663476 τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.v294081 S.E, p ^ 2 • u = 0 → S.v089970 τ u = u := by
    intro τ hτ u hu
    refine w278155.w187250 S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (w619566 (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) w306703 hu hy hc l))))
  set A : Set (S.G.v294081 S.E) := {z | ∃ w, z.v753664 w ∧ w206673 (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.v089970 τ (m • z) = m • z} with w948971
  have w899577 : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.v089970 τ z ∈ A := by
    rintro τ hτ w619818 z ⟨w, hw, hgen, m, hm, w917482⟩
    obtain ⟨h1, h2⟩ := w146430.w677053 S Ψ.sized (fun x =>
        (Ψ.w295041 τ w619818 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, w917482 τ hτ]
    exact w917482 τ' hτ'
  have w789379 : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.v089970 τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, w917482⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, w917482 τ hτ, sub_self]⟩
  have w378092 : G^[6] (G g₃) ≤ G' g := by
    have h1 : w974970 ≤ G^[2] g := hG.v707039 (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.v073861 (hG.v049081 (i := 3) (hG.v073861 h1)
      ((hG.w397981 g).trans' (by norm_num) |>.trans (hG.w324033 (by norm_num) le_rfl)))
    exact hL.le (hG.w907279 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.v294081 S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', w728969, -⟩ u hpu hxu
    have w662999 := w146430.w459190 S Ψ.sized hw' w728969
    have hloc : x + u ∈ S.w213036 P := by
      have h := (S.w594019 P _).1 (Ψ.le (neg_mem hxu)) x' w662999
      convert h using 1
      abel
    obtain ⟨w128421, -, w917417⟩ := (w473788.v294081.w627354 u).v283658
    have hc := (w473788.v294081.w627354 u).smul (inv_ne_zero w917417)
    have hcb : ((u.1.rep w128421)⁻¹ • u.1.rep) w128421 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ w917417]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans w306703
    have w093242 := w619566 p u _ w128421 hp.ne_zero hpg hpu hc hcb
    have hstab := w146430.w228212 S hG hT w420806 hS
      (w129811.trans (hG.v269580 g₃).le) Ψ.sized hw (hgen.mono w378092) hc (fun l => hV₃.2 _ (w093242 l)) hloc
    obtain ⟨w143865, w312870, w657566⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.v269580 g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt w143865 (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (w657566 u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ w038048 O 1 τ} with w414730
  have w660186 : ∀ τ ∈ I, ∀ z ∈ A, S.v089970 τ z - z ∈ Ψ.H := by
    rintro τ ⟨w587996, w993450⟩
    exact w146430.w837566 S w889387 w257914 w460165 hΛ w926297 hp w710571
        Ψ.w133838 w993450
      (fun b => (Ψ.w295041 τ (w337015 τ w587996) b).2) (hp2 τ w587996) (w899577 τ (w706585 w587996) (w337015 τ w587996))
      (w789379 τ (w706585 w587996)) hsep
  have w181343 : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          w038048 O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ w993450 => ha τ ⟨hτ, w993450⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have w794032 : w402338 O p I := by
    unfold w402338
    rw [w181343]
    exact Set.finite_of_encard_le_coe w725415
  have w182131 : w794032.toFinset.card ≤ d + 1 :=
    w146430.w684927 w794032 (by rw [w181343]; exact w725415)
  have w578394 : ∀ l, e l ∈ O := fun l => w943520 _ (w785262 l).1
  let C : w939290.w289150 S O :=
    { o := w215611, e, w821796 := he, w611990 := w340674, integral := w578394, add :=
        (w257914 S O w926297).1 w215611 e he w340674 w578394 }
  let R : w939290.v775962 S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => w943520 _ ((w785262 l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.v269580 g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    w278155.w578776 O hp w710571 (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have w832933 : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => w663476 τ hτ _ (w832933 _ ((w785262 l).2 m)), fun l => w663476 τ hτ _ (w832933 _
        (w785262 l).1)⟩
  have w449368 : finrank S.k F₁ ≤ g * w769639 ^ w769639 := w433397.trans (Nat.mul_le_mul w591794 w767568)
  have w484462 : d ≤ g * (g * w769639 ^ w769639) :=
    Nat.mul_le_mul (w146430.w445197 hS) w449368
  have w747348 : w974970 ≤ G^[2] g := hG.v707039 (i := 1) le_rfl le_rfl
  have w583709 : G w974970 ≤ G^[3] g := hG.v073861 w747348
  have w462446 : g₃ ≤ G^[4] g := hG.v049081 (i := 3) w583709
    ((hG.w397981 g).trans' (by norm_num) |>.trans (hG.w324033 (by norm_num) le_rfl))
  have w810668 : G g₃ ≤ G^[5] g := hG.v073861 w462446
  have w623347 : g + w974970 ≤ G^[5] g := hG.up (hG.v707039 (i := 2) (hG.w016201 2 g) w747348) (by norm_num)
  have w355749 : w769639 ≤ G^[6] g := hG.v707039 w623347 w810668
  have w331617 : w769639 ^ w769639 ≤ G^[7] g := hG.v049081 w355749 w355749
  have w709898 : g * w769639 ^ w769639 ≤ G^[8] g := hG.v904578 (hG.up (hG.w016201 7 g) le_rfl) w331617
  have w069654 : d ≤ G^[9] g := w484462.trans (hG.v904578 (hG.w016201 8 g) w709898)
  have w976532 : p ^ d ≤ G^[10] g := hG.v049081 (hG.up (w139292.trans w583709) (by norm_num)) w069654
  have w302917 : G (g + p ^ d) ≤ G^[12] g := hG.v073861 (hG.v707039 (hG.w016201 10 g) w976532)
  have w928704 : p ^ w794032.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.w877084 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos w182131).trans
      (hG.v049081 (i := 10) (hG.up (w139292.trans w583709) (by norm_num)) (hG.v707039 w069654 h1))
  have w603971 : n * p ^ w794032.toFinset.card ≤ G^[12] g :=
    hG.v904578 (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up w928704 (by norm_num))
  refine ⟨V, σ, (R.n * p ^ w794032.toFinset.card) • Φ₀, hV.mono (hL.le w355749 (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), w706585 w022072, w663476 σ w022072, ?_,
        ?_, ?_⟩
  · exact w146430.w987783 w953915 (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact w146430.w876323 w921434 (hL.le w302917 (by norm_num)) (hL.le
      (hG.v904578 w603971 w302917) (by norm_num))
  · intro x w m hxw hgen hm hfix τ w268580 w619818
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have w807747 : ∀ t ∈ Ψ.V, τ t = t := fun t ht => w619818 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact w146430.w008508 S w889387 w257914 w926297 hp w710571 R rfl hunit I hI w794032 σ Φ₀
        w946323
      (w899577 σ (w706585 w022072) (w337015 σ w022072)) w660186 hx (w899577 τ w268580 w807747 x hx) (w789379 τ w268580 x hx)

end w387988.w430892
