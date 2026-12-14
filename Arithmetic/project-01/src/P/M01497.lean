import Mathlib
import P.M07519
set_option autoImplicit false

noncomputable section

namespace w810138.F

open MvPolynomial

private theorem w310208 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

private theorem w203803 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w478944 y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem w864450 {κ : Type} {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem w639081 {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ w704162 θ K) {a b : A} (h : w478944 (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, w310208 hP]
  simp [hs]

private theorem w319034 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : v556251 X (w704162 θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : w478944 (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => w639081 (hT hf) h)

private theorem w401361 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : v089376 X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, w310208 (hP.map _), hσ]
  simp [hs]

private theorem w940604 (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem w588522 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : v089376 X θ σ.symm a b) : v089376 X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have w619246 : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero w619246, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ w619246]

private theorem w298809 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ w704162 θ K)
    {p p' : A} (h : v089376 X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have w428092 : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := w401361 h hP
  rw [w428092] at key
  exact key.symm

private theorem w467401 (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (w340002 : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem w143563 : (w340002 : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem w708074 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem w587908 {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (w854993 : K ⊆ K') {W : Set A}
    (hW : w174506 θ K W) : w174506 θ K' W := fun k P hP w755951 =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => w854993 (hQ.2.1 m), hQ.2.2⟩) (hW k P hP w755951)

end w810138.F

open MvPolynomial

theorem w810138.F.w773204 : w810138.F.w966260 → w810138.F.w975152 → w810138.F.w738794 → w810138.F.w513889 → w810138.F.w260135 → w810138.F.w645496 := by
  intro hN1 hTR w205450 w053404 hP2 A κ _ X θ 𝒯 w060384 sp w632472 ζ hM hS
  have w554663 : ∀ W W', W ⊆ W' → dim X (w357546 θ) W ≤ dim X (w357546 θ) W' :=
    (hN1 A X (w357546 θ) (w205450 A κ X θ 𝒯 hM).1).2.2.2.1
  have w043600 : ∀ K : Set ℂ, (w340002 : Set ℂ) ⊆ K → ∀ p ∈ X, v807956 X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have w217862 := (hS.least p hp).1
    obtain ⟨hsub, w799057⟩ := hS.sub _ w217862.1
    obtain ⟨T, hT, w971312⟩ := ((w053404 A κ X θ).1 _ hsub.1).2.1 K (w810138.F.w587908 hK w799057)
    have hp' := w217862.2
    rw [w971312] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W w340002 hW w810138.F.w143563
    have hpX : p ∈ X := w810138.F.w708074 hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (w043600 _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := w043600 K (w810138.F.w467401 K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X (w357546 θ) S = n} = dim X (w357546 θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', w328628, rfl⟩
      exact w554663 _ _ ((hS.least p hp).2 ⟨hS', w328628 hpW⟩)
    simp only [w316019, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have w597539 : w003027 X (w357546 θ) (v089376 X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.w670872 σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.w670872 σ.symm hσ' τ' hτ'
        exact ⟨τ, w810138.F.w588522 h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (w810138.F.w401361 h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := w810138.F.w401361 h (hP.map σ.symm.toRingHom)
        rw [w810138.F.w940604] at key
        exact key.symm
    have w949226 : ∀ a b, a ∈ X → b ∈ X → w478944 (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (w810138.F.w319034 (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have w204046 : ∀ p p', v089376 X θ σ p p' → dim X (w357546 θ) (sp p') = dim X (w357546 θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.w670872 σ hσ p h.1
      have w484628 : w478944 (θ p'') (θ p') := w810138.F.w864450 (w810138.F.w203803 h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (w949226 _ _ h''.2.1 h.2.1 w484628).antisymm
        (w949226 _ _ h.2.1 h''.2.1 (w810138.F.w203803 w484628))
      rw [← heq, hd]
    refine ⟨w597539, fun p p' h => ⟨w204046 p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, v556251 X (w704162 θ K) V → ∀ a b, v089376 X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => w810138.F.w298809 hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (w810138.F.w298809 hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, w002257, hWV, hdim, w217862⟩
    have w702202 := (hTR A X (w357546 θ) _ w597539).1
    obtain ⟨-, hmem, -, w823409, w466263⟩ := (hTR A X (w357546 θ) _ w702202).2 W hW.1
    have w041650 : dim X (w357546 θ) (w373349 (flip (v089376 X θ σ)) W) = dim X (w357546 θ) W := by
      simp only [dim, w466263]
    refine ⟨w373349 (flip (v089376 X θ σ)) W, w823409 hW, (hmem p' p h).mp w002257, ?_, w041650.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [w041650, ← w204046 τ y hR, ← w204046 p p' h]
      exact w217862 y hy
