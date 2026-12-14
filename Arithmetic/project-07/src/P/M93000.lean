module
public import P.M35431
public import P.M50243
public import P.M77296
public import P.M98598
public import P.M55368
public import P.M78374
public import P.M79592

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

section Range

variable {K : Type} [Field K] (ι : K →+* ℂ) {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ}

open Classical in
private lemma w853208 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ ι.fieldRange) (hy : y ∈ ι.fieldRange) :
    Point.some x y hxy ∈ (w565881 ι h).range := by
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hy
  subst h
  have hab : W.toAffine.Nonsingular a b := (W.toAffine.map_nonsingular ι.injective a b).1 hxy
  obtain ⟨_, e⟩ := w038762 ι rfl hab
  exact ⟨_, e⟩

open Classical in
private lemma w212496 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hP : Point.some x y hxy ∈ (w565881 ι h).range) :
    x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  obtain ⟨P, hP⟩ := hP
  subst h
  cases P with
  | zero =>
    have h0 : w565881 ι rfl (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hP.symm.trans h0)).elim
  | some a b hab =>
    obtain ⟨_, e⟩ := w038762 ι rfl hab
    obtain ⟨rfl, rfl⟩ := Point.some.inj (e.symm.trans hP)
    exact ⟨RingHom.mem_fieldRange_self ι a, RingHom.mem_fieldRange_self ι b⟩

private lemma w117849 (h : W.map ι = V) :
    V.a₁ ∈ ι.fieldRange ∧ V.a₃ ∈ ι.fieldRange ∧ V.b₂ ∈ ι.fieldRange := by
  subst h
  exact ⟨RingHom.mem_fieldRange_self ι _, RingHom.mem_fieldRange_self ι _,
    (map_b₂ W ι).symm ▸ RingHom.mem_fieldRange_self ι _⟩

private lemma w329986 (h : W.map ι = V) {L : PeriodPair} {w : ℂ}
    (hp : L.weierstrassP w ∈ ι.fieldRange) (hd : L.derivWeierstrassP w ∈ ι.fieldRange) :
    w204964 V L w ∈ ι.fieldRange ∧ w342006 V L w ∈ ι.fieldRange := by
  obtain ⟨h₁, h₃, h₂⟩ := w117849 ι h
  have hX : w204964 V L w ∈ ι.fieldRange := sub_mem hp (div_mem h₂ (ofNat_mem _ 12))
  exact ⟨hX, div_mem (sub_mem (sub_mem hd (mul_mem h₁ hX)) h₃) (ofNat_mem _ 2)⟩

open Classical in
private lemma w538625 (hF : w513139) (h : W.map ι = V)
    {L : PeriodPair} (hL : w266749 V L) {w : ℂ} (hw : w ∉ L.lattice)
    (hP : w778996 V L w ∈ (w565881 ι h).range) :
    L.weierstrassP w ∈ ι.fieldRange ∧ L.derivWeierstrassP w ∈ ι.fieldRange := by
  obtain ⟨hns, e⟩ := w251174 hF hL hw
  rw [e] at hP
  obtain ⟨hx, hy⟩ := w212496 ι h hns hP
  obtain ⟨h₁, h₃, h₂⟩ := w117849 ι h
  have w188036 : L.weierstrassP w = w204964 V L w + V.b₂ / 12 := by
    rw [w204964, sub_add_cancel]
  have w121947 : L.derivWeierstrassP w = 2 * w342006 V L w + V.a₁ * w204964 V L w + V.a₃ := by
    rw [w342006]
    ring
  refine ⟨w188036 ▸ add_mem hx (div_mem h₂ (ofNat_mem _ 12)), w121947 ▸ ?_⟩
  exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hy) (mul_mem h₁ hx)) h₃

end Range

open Classical in
private lemma w053227 (hU : w778656) (hF : w513139)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : w266749 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : w778996 _ L t ∈ (w565881 ι h).range := by
  by_cases w262778 : t ∈ L.lattice
  · rw [(w827381 hF hL t).2 w262778]
    exact zero_mem _
  obtain ⟨hns, e⟩ := w251174 hF hL w262778
  rw [← nsmul_eq_mul] at ht
  have w683593 : n • w778996 (W.map σ) L t = 0 :=
    (map_nsmul (w691310 hF hL) n t).symm.trans
      ((w827381 hF hL _).2 ht)
  rw [e] at w683593 ⊢
  obtain ⟨hx, hy⟩ := w216671 hU hF W σ hΔ hn hns w683593
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (w019208 ι hx)
  obtain ⟨b, hb⟩ := RingHom.mem_range.1 (w019208 ι hy)
  exact w853208 ι h hns (ha ▸ RingHom.mem_fieldRange_self ι a)
    (hb ▸ RingHom.mem_fieldRange_self ι b)

open Classical in
theorem w405787 (hU : w778656) (hF : w513139) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h₁ : (W₁.baseChange (AlgebraicClosure F)).map ι = W₁.map σ)
    (h₂ : (W₂.baseChange (AlgebraicClosure F)).map ι = W₂.map σ) {L₁ L₂ : PeriodPair}
    (hL₁ : w266749 (W₁.map σ) L₁) (hL₂ : w266749 (W₂.map σ) L₂) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (hmul : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice)
    {Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point}
    (hΨ : ∀ z, Ψ (w778996 _ L₁ z) = w778996 _ L₂ (β * z)) (P : w316265 W₁) :
    Ψ (w565881 ι h₁ P) ∈ (w565881 ι h₂).range := by
  obtain ⟨z, hz⟩ := w803032 hF hL₁ (w565881 ι h₁ P)
  rw [← hz, hΨ]
  by_cases w419629 : β * z ∈ L₂.lattice
  · rw [(w827381 hF hL₂ _).2 w419629]
    exact zero_mem _
  have w814361 : β ≠ 0 := by
    rintro rfl
    exact w419629 (by simp)
  obtain ⟨L', hL', -, -, -⟩ := w577245 L₂ w814361
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := w444162 hle
  obtain ⟨n, hn, w000006⟩ := w633071 hle
  have w799983 : z ∉ L'.lattice := fun h ↦ w419629 ((hL' z).1 h)
  obtain ⟨w188036, w121947⟩ := w234534 w814361 hL' hs z
  have hPz : w778996 _ L₁ z ∈ (w565881 ι h₁).range := hz ▸ ⟨P, rfl⟩
  have w462405 : ∀ t ∈ s, w778996 _ L₁ t ∈ (w565881 ι h₁).range := fun t ht ↦
    w053227 hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (w000006 t (hs.2.1 t ht).1)
  have w889529 : ∀ t ∈ s, w778996 _ L₁ (z - t) ∈ (w565881 ι h₁).range := by
    intro t ht
    have e := w078145 hF hL₁ (z - t) t
    rw [sub_add_cancel] at e
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem hPz (w462405 t ht)
  have hz₁ : z ∉ L₁.lattice := fun h ↦ w799983 (hle h)
  have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
    w799983 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
  have hR := fun w hw hP ↦ w538625 ι hF h₁ hL₁ (w := w) hw hP
  have w668084 : β ∈ ι.fieldRange := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (w019208 ι hβ)
    exact hb ▸ RingHom.mem_fieldRange_self ι b
  have hp : L₂.weierstrassP (β * z) ∈ ι.fieldRange := by
    rw [w188036]
    refine mul_mem (pow_mem (inv_mem w668084) 2) (add_mem (hR z hz₁ hPz).1 (sum_mem fun t ht ↦ ?_))
    exact sub_mem (hR _ (hzt t ht) (w889529 t ht)).1 (hR t (hs.2.1 t ht).2 (w462405 t ht)).1
  have hd : L₂.derivWeierstrassP (β * z) ∈ ι.fieldRange := by
    rw [w121947]
    refine mul_mem (pow_mem (inv_mem w668084) 3) (add_mem (hR z hz₁ hPz).2 (sum_mem fun t ht ↦ ?_))
    exact (hR _ (hzt t ht) (w889529 t ht)).2
  obtain ⟨hns, e⟩ := w251174 hF hL₂ w419629
  obtain ⟨hX, hY⟩ := w329986 ι h₂ hp hd
  rw [e]
  exact w853208 ι h₂ hns hX hY

end w387988
