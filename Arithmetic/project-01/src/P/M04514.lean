module
public import P.M13652
public import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

theorem w108478 {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (hf : ∀ c, Differentiable ℂ (f c)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ fun t => eval (fun c => f c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p c hp => simp only [map_mul, eval_X]; exact hp.mul (hf c)

theorem w736125 (w706694 : w581263)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (P : MvPolynomial (w935068 g M) ℂ)
    {V : Set (Fin g → ℂ)} (hV : IsOpen V) (w713276 : V.Nonempty)
    (h0 : ∀ z ∈ V, eval (fun c => w304546 M τ z c) P = 0) (z : Fin g → ℂ) :
    eval (fun c => w304546 M τ z c) P = 0 := by
  obtain ⟨z₀, hz₀⟩ := w713276
  set φ : ℂ → ℂ := fun t => eval (fun c => w304546 M τ (z₀ + t • (z - z₀)) c) P with hφ
  have hd : Differentiable ℂ φ :=
    w108478 (fun c t => w304546 M τ (z₀ + t • (z - z₀)) c)
      (fun c => w706694 g M τ hτ c z₀ (z - z₀)) P
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have w000881 : φ =ᶠ[nhds 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) w000881 (Set.mem_univ 1)
  simpa [hφ] using this

theorem w591444 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P z =
      eval (fun c => w304546 M τ z c) (map i P) := by
  rw [eval_map]
  change Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z (eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  rfl

theorem w619381 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L i τ M ↔ ∀ z, eval (fun c => w304546 M τ z c) (map i P) = 0 := by
  rw [w798904, RingHom.mem_ker, funext_iff]
  simp only [w591444, Pi.zero_apply]

theorem w838886 (w706694 : w581263) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (P : MvPolynomial (w935068 g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V)
    (w713276 : V.Nonempty) (h0 : ∀ z ∈ V, eval (fun c => w304546 M τ z c) (map i P) = 0) :
    P ∈ w798904 L i τ M :=
  (w619381 i τ P).2 (w736125 w706694 hτ _ hV w713276 h0)

section Cone

variable (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M)

abbrev w652148 [(w798904 L i τ M).IsPrime] : Type :=
  FractionRing (MvPolynomial (w935068 g M) L ⧸ w798904 L i τ M)

def w545997 [(w798904 L i τ M).IsPrime] :
    MvPolynomial (w935068 g M) L →ₐ[L] w652148 M L i τ :=
  (IsScalarTower.toAlgHom L (MvPolynomial (w935068 g M) L ⧸ w798904 L i τ M)
    (w652148 M L i τ)).comp (Ideal.Quotient.mkₐ L (w798904 L i τ M))

theorem w981859 [(w798904 L i τ M).IsPrime] :
    w099430 L i τ M (w652148 M L i τ) (w545997 M L i τ) := by
  ext P
  simp only [RingHom.mem_ker, w545997, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem w381411 [(w798904 L i τ M).IsPrime] (w706694 : w581263)
    (hτ : w137641 τ) (P Q : MvPolynomial (w935068 g M) L) {V : Set (Fin g → ℂ)}
    (hV : IsOpen V) (w713276 : V.Nonempty)
    (h : ∀ z ∈ V, eval (fun c => w304546 M τ z c) (map i P) =
      eval (fun c => w304546 M τ z c) (map i Q)) :
    w545997 M L i τ P = w545997 M L i τ Q := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change P - Q ∈ RingHom.ker (w545997 M L i τ).toRingHom
  rw [show RingHom.ker (w545997 M L i τ).toRingHom = w798904 L i τ M from
    w981859 M L i τ]
  exact w838886 w706694 i hτ _ hV w713276 fun z hz => by simp [h z hz]

end Cone


open CategoryTheory AlgebraicGeometry

namespace w864268

private lemma w504374 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    w331436 P U' (Y.presheaf.map (homOfLE hle).op s) = w331436 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  rw [w331436, w331436, dif_pos h, dif_pos h']
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma w727760 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    w331436 P U (s + s') = w331436 P U s + w331436 P U s' := by
  simp only [w331436, dif_pos h, map_add]

private lemma w422939 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    w331436 P U (s * s') = w331436 P U s * w331436 P U s' := by
  simp only [w331436, dif_pos h, map_mul]

variable {F : Type} [Field F] (A : w864268 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.v566686 σ)

private lemma w185108 {U U' : A.toOver.left.Opens} (hU : Nonempty (U : Set A.toOver.left))
    (hU' : Nonempty (U' : Set A.toOver.left)) :
    Nonempty ((U ⊓ U' : A.toOver.left.Opens) : Set A.toOver.left) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨x', hx'⟩⟩ := hU'
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨⟨y, hy, hy'⟩⟩

theorem w754741.mono {f : A.v777681} {h : (Fin n → ℂ) → ℂ} {V V' : Set (Fin n → ℂ)}
    (hf : A.w754741 ψ f h V) (hV : V' ⊆ V) : A.w754741 ψ f h V' := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => w573381 z (hV hz)⟩

private lemma w754741.v279246 {f f' : A.v777681} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.w754741 ψ f h V) (hf' : A.w754741 ψ f' h' V)
    (op : ∀ W : A.toOver.left.Opens, Γ(A.toOver.left, W) → Γ(A.toOver.left, W) →
      Γ(A.toOver.left, W))
    (w168878 : ℂ → ℂ → ℂ) (opf : A.v777681 → A.v777681 → A.v777681)
    (w732136 : ∀ (W : A.toOver.left.Opens) [Nonempty W] (s s' : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom (op W s s') =
        opf ((A.toOver.left.germToFunctionField W).hom s)
          ((A.toOver.left.germToFunctionField W).hom s'))
    (w107972 : ∀ (W : A.toOver.left.Opens) (P : Spec (.of ℂ) ⟶ A.toOver.left), ⊤ ≤ P ⁻¹ᵁ W →
      ∀ s s' : Γ(A.toOver.left, W),
        w331436 P W (op W s s') = w168878 (w331436 P W s) (w331436 P W s')) :
    A.w754741 ψ (opf f f') (fun z => w168878 (h z) (h' z)) V := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  obtain ⟨x⟩ := A.w185108 hU hU'
  refine ⟨U ⊓ U', ⟨⟨x.1, x.2⟩⟩, op _ (A.toOver.left.presheaf.map (homOfLE inf_le_left).op s)
    (A.toOver.left.presheaf.map (homOfLE inf_le_right).op s'), ?_, fun z hz => ?_⟩
  · rw [w732136, ← hs, ← hs']
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  · have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(w573381 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨h3, ?_⟩
    show w168878 (h z) (h' z) = _
    rw [w107972 _ _ h3, w504374 _ _ _ h3, w504374 _ _ _ h3, (w573381 z hz).2,
      (hv' z hz).2]

theorem w754741.add {f f' : A.v777681} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.w754741 ψ f h V) (hf' : A.w754741 ψ f' h' V) :
    A.w754741 ψ (f + f') (h + h') V :=
  hf.v279246 A ψ hf' (fun _ => (· + ·)) (· + ·) (· + ·) (fun _ _ _ _ => map_add _ _ _)
    fun _ P hP s s' => w727760 P hP s s'

theorem w754741.mul {f f' : A.v777681} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.w754741 ψ f h V) (hf' : A.w754741 ψ f' h' V) :
    A.w754741 ψ (f * f') (h * h') V :=
  hf.v279246 A ψ hf' (fun _ => (· * ·)) (· * ·) (· * ·) (fun _ _ _ _ => map_mul _ _ _)
    fun _ P hP s s' => w422939 P hP s s'

theorem w503452 (k : F) (V : Set (Fin n → ℂ)) :
    A.w754741 ψ (algebraMap F A.v777681 k) (fun _ => σ k) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv k), rfl,
    fun z _ => ⟨fun _ _ => trivial, ?_⟩⟩
  have hw : (Additive.toMul (ψ z)).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul (ψ z))
  have htop : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [w331436, dif_pos htop]
  have key : ∀ (Q : Spec (.of ℂ) ⟶ Spec (.of F)) (e : ⊤ ≤ Q ⁻¹ᵁ ⊤),
      Q = Spec.map (CommRingCat.ofHom σ) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (Q.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of F)).inv k)) = σ k := by
    rintro Q e rfl
    rw [show (Spec.map (CommRingCat.ofHom σ)).appLE ⊤ ⊤ e =
      (Spec.map (CommRingCat.ofHom σ)).appTop from Scheme.Hom.appLE_eq_app _]
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  show σ k = _
  rw [← key _ (fun _ _ => trivial) hw]
  congr 1

theorem w754741.v633342 {f : A.v777681} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.w754741 ψ f h V) (hf' : A.w754741 ψ f h' V) : ∀ z ∈ V, h z = h' z := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  intro z hz
  obtain ⟨x⟩ := A.w185108 hU hU'
  have inj := @Scheme.germToFunctionField_injective _ _ (U ⊓ U') ⟨⟨x.1, x.2⟩⟩
  have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
    fun y hy => ⟨(w573381 z hz).1 hy, (hv' z hz).1 hy⟩
  have hres : A.toOver.left.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s =
      A.toOver.left.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op s' := by
    apply inj
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    exact hs.trans hs'.symm
  rw [(w573381 z hz).2, (hv' z hz).2, ← w504374 _ inf_le_left s h3,
    ← w504374 _ inf_le_right s' h3, hres]

theorem w754741.congr {f : A.v777681} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.w754741 ψ f h V) (hh : ∀ z ∈ V, h z = h' z) : A.w754741 ψ f h' V := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => ⟨(w573381 z hz).1, (hh z hz).symm.trans (w573381 z hz).2⟩⟩

theorem w797705 {m : ℕ} (c : Fin m → F) (f : Fin m → A.v777681)
    (h : Fin m → (Fin n → ℂ) → ℂ) {V : Set (Fin n → ℂ)}
    (hf : ∀ k, A.w754741 ψ (f k) (h k) V) :
    A.w754741 ψ (∑ k, algebraMap F A.v777681 (c k) * f k)
      (fun z => ∑ k, σ (c k) * h k z) V := by
  suffices ∀ s : Finset (Fin m), A.w754741 ψ (∑ k ∈ s, algebraMap F A.v777681 (c k) * f k)
      (fun z => ∑ k ∈ s, σ (c k) * h k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using A.w503452 ψ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((A.w503452 ψ (c k) V).mul A ψ (hf k)).add A ψ ih).congr A ψ ?_
    intro z _
    simp [Finset.sum_insert hk]

end w864268

section w801242

variable {L : Type} [Field L]

def w058056 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) : ℂ :=
  eval (fun c => w304546 M τ z c) (map i P)

variable {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

@[simp] theorem w895576 (P Q : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    w058056 i τ M (P * Q) z = w058056 i τ M P z * w058056 i τ M Q z := by
  simp [w058056]

@[simp] theorem w753005 (P Q : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    w058056 i τ M (P + Q) z = w058056 i τ M P z + w058056 i τ M Q z := by
  simp [w058056]

@[simp] theorem w401334 (a : L) (z : Fin g → ℂ) :
    w058056 i τ M (C a : MvPolynomial (w935068 g M) L) z = i a := by
  simp [w058056]

@[simp] theorem w061783 (z : Fin g → ℂ) :
    w058056 i τ M (1 : MvPolynomial (w935068 g M) L) z = 1 := by
  simp [w058056]

@[simp] theorem w914459 (c : w935068 g M) (z : Fin g → ℂ) :
    w058056 i τ M (X c : MvPolynomial (w935068 g M) L) z = w304546 M τ z c := by
  simp [w058056]

variable [(w798904 L i τ M).IsPrime]

theorem w939797 :
    RingHom.ker (w545997 M L i τ) = w798904 L i τ M :=
  w981859 M L i τ

theorem w854512 {Q : MvPolynomial (w935068 g M) L} {z : Fin g → ℂ}
    (hz : w058056 i τ M Q z ≠ 0) : w545997 M L i τ Q ≠ 0 := by
  intro h0
  have hmem : Q ∈ w798904 L i τ M := by
    rw [← w939797]
    exact RingHom.mem_ker.2 h0
  exact hz ((w619381 i τ Q).1 hmem z)

private lemma w526741 {P Q : MvPolynomial (w935068 g M) L}
    (h : w545997 M L i τ P = w545997 M L i τ Q) (z : Fin g → ℂ) :
    w058056 i τ M P z = w058056 i τ M Q z := by
  have hmem : P - Q ∈ w798904 L i τ M := by
    rw [← w939797, RingHom.mem_ker, map_sub, h, sub_self]
  have := (w619381 i τ _).1 hmem z
  rw [map_sub, eval_sub, sub_eq_zero] at this
  exact this

variable (i τ M) in
def w988929 (x : w652148 M L i τ) (w : (Fin g → ℂ) → ℂ) (V : Set (Fin g → ℂ)) :
    Prop :=
  ∃ P Q : MvPolynomial (w935068 g M) L,
    x = w545997 M L i τ P / w545997 M L i τ Q ∧
      ∀ z ∈ V, w058056 i τ M Q z ≠ 0 ∧ w z = w058056 i τ M P z / w058056 i τ M Q z

variable {x x' : w652148 M L i τ} {w w' : (Fin g → ℂ) → ℂ} {V V' : Set (Fin g → ℂ)}

theorem w988929.mono (hx : w988929 M i τ x w V) (h : V' ⊆ V) :
    w988929 M i τ x w V' := by
  obtain ⟨P, Q, hx, w573381⟩ := hx
  exact ⟨P, Q, hx, fun z hz => w573381 z (h hz)⟩

theorem w988929.congr (hx : w988929 M i τ x w V) (h : ∀ z ∈ V, w z = w' z) :
    w988929 M i τ x w' V := by
  obtain ⟨P, Q, hx, w573381⟩ := hx
  exact ⟨P, Q, hx, fun z hz => ⟨(w573381 z hz).1, (h z hz).symm.trans (w573381 z hz).2⟩⟩

theorem w988929.eq (w706694 : w581263) (hτ : w137641 τ) (hV : IsOpen V)
    (w713276 : V.Nonempty) (hx : w988929 M i τ x w V) (hx' : w988929 M i τ x' w V) :
    x = x' := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := w713276
  have hQ := w854512 (hPQ z₀ hz₀).1
  have hQ' := w854512 (hPQ' z₀ hz₀).1
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul]
  refine w381411 M L i τ w706694 hτ _ _ hV ⟨z₀, hz₀⟩ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨w860464, h2'⟩ := hPQ' z hz
  have := h2.symm.trans h2'
  rw [div_eq_div_iff h1 w860464] at this
  simpa [w058056] using this

theorem w988929.v258802 (hx : w988929 M i τ x w V)
    (hx' : w988929 M i τ x w' V) : ∀ z ∈ V, w z = w' z := by
  obtain ⟨P, Q, hx, hPQ⟩ := hx
  obtain ⟨P', Q', hx', hPQ'⟩ := hx'
  intro z hz
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨w860464, h2'⟩ := hPQ' z hz
  have hQ := w854512 h1
  have hQ' := w854512 w860464
  have heq : w545997 M L i τ (P * Q') = w545997 M L i τ (P' * Q) := by
    rw [map_mul, map_mul, ← div_eq_div_iff hQ hQ', ← hx, ← hx']
  have := w526741 heq z
  rw [w895576, w895576] at this
  rw [h2, h2', div_eq_div_iff h1 w860464, this]

variable (i τ M) in
theorem w530802 (a : L) (V : Set (Fin g → ℂ)) :
    w988929 M i τ (algebraMap L _ a) (fun _ => i a) V :=
  ⟨C a, 1, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes],
    fun z _ => by simp⟩

theorem w988929.add (w713276 : V.Nonempty) (hx : w988929 M i τ x w V)
    (hx' : w988929 M i τ x' w' V) : w988929 M i τ (x + x') (w + w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := w713276
  have hQ := w854512 (hPQ z₀ hz₀).1
  have hQ' := w854512 (hPQ' z₀ hz₀).1
  refine ⟨P * Q' + Q * P', Q * Q', by rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul],
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨w860464, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, w860464], ?_⟩
  rw [Pi.add_apply, h2, h2', div_add_div _ _ h1 w860464]
  simp

theorem w988929.mul (hx : w988929 M i τ x w V)
    (hx' : w988929 M i τ x' w' V) : w988929 M i τ (x * x') (w * w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  refine ⟨P * P', Q * Q', by rw [div_mul_div_comm, map_mul, map_mul], fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨w860464, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, w860464], ?_⟩
  rw [Pi.mul_apply, h2, h2', div_mul_div_comm]
  simp

theorem w592354 (w713276 : V.Nonempty) {m : ℕ} (a : Fin m → L)
    (x : Fin m → w652148 M L i τ) (w : Fin m → (Fin g → ℂ) → ℂ)
    (hx : ∀ k, w988929 M i τ (x k) (w k) V) :
    w988929 M i τ (∑ k, algebraMap L _ (a k) * x k) (fun z => ∑ k, i (a k) * w k z) V := by
  suffices ∀ s : Finset (Fin m), w988929 M i τ (∑ k ∈ s, algebraMap L _ (a k) * x k)
      (fun z => ∑ k ∈ s, i (a k) * w k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using w530802 M i τ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((w530802 M i τ (a k) V).mul (hx k)).add w713276 ih).congr ?_
    intro z _
    simp [Finset.sum_insert hk]

end w801242

end w439130.w611278
