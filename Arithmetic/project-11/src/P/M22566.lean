import P.M52375

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328 w820376.w552837
open Fintype (card)

namespace w592935

theorem w586498 (hB : w450958) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P := (hB ι ι g g' P P).1 h hP

theorem w721313 (hB : w450958) {ι : Type} (i : ι) : v992012 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem w231464 (hB : w450958) {ι : Type} (g : ℕ) : v992012 g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem w002415 (hB : w450958) {ι : Type} (g : ℕ) : v992012 g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem w480969 (hB : w450958) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : v992012 g P) :
    v992012 g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem w996726 (hB : w450958) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : v992012 g P)
    (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem w954167 (hB : w450958) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : v992012 g P) (i : ι) : v992012 (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem w903527 (hB : w450958) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : v992012 g P) : v992012 g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem w975226 (hB : w450958) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, v992012 g (M i j)) :
    v992012 (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem w339404 (hB : w450958) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : v992012 g R)
    (a : ι →₀ ℕ) : v992012 g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem w303709 {N g W D l' : ℕ} : g ≤ w326601 N g W D l' := by
  unfold w326601 w023100
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem w605747 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    w326601 N g W D l' := by
  unfold w326601 w023100
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem w276559 {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w002467 c y P = aeval (Sum.elim c y) P := by
  simp [w002467, aeval_def, algebraMap_int_eq]

theorem w385572 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        w002467 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, w276559, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : w450958) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : w482214 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : v992012 G P) (h0 : w002467 c₀ (q ∘ pt) P
        = 0) :
    w002467 c (v ∘ pt) P = 0 := by
  rw [← w385572]
  exact hI _ (w903527 hB _ hP) (by rw [w385572]; exact h0)

theorem w247743 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : w450958) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : w482214 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : v992012 B P) (w489823 : B + 2 ≤ G) (p : Ξ)
    (hp : q p = w002467 c₀ (q ∘ pt) P) : w002467 c (v ∘ pt) P = v p := by
  have hb : v992012 (B + 1) (rename (Sum.map id pt) P) :=
    w903527 hB _ (w586498 hB (by omega) hP)
  have hX : v992012 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    w480969 hB (w586498 hB (by omega) (w721313 hB _))
  have h := hI _ (w586498 hB w489823 (w996726 hB hb hX)) (by
    rw [map_add, map_neg, w385572, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, w385572, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem w045399 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    w408800.v126221.subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add p q hp hq => simp only [w408800.v126221.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [w408800.v126221.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem v609126 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (w408800.v126221.subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)).coeff m) := by
  rw [w045399, coeff_map]
  rfl

theorem w891166 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (w408800.v126221.subst c P) = w002467 c y P := by
  rw [w276559]
  induction P using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add p q hp hq => simp only [w408800.v126221.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [w408800.v126221.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem w021125 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (w408800.v126221.subst c P) =
        w408800.v126221.subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add p q hp hq => simp only [w408800.v126221.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [w408800.v126221.subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem w337286 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (v882934 fun i => w408800.v126221.subst c (ρ i)) =
      w002467 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (v882934 fun i => w408800.v126221.subst c (ρ i)) =
      w408800.v126221.subst c (Matrix.of
          fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [v882934, show w408800.v126221.subst c (Matrix.of
        fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
        MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact w021125 c (Sum.inr j) (ρ i)
  rw [h, w891166]

theorem w762393 {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    w002467 c y (Matrix.of
        fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
      (R i)).det = (Matrix.of
          fun i j => if i ∈ E then (if i = j then 1 else 0) else w002467 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem w347637 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : v963597 σ r}
    {𝒩 : w851305 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ}
    {nm : Ξ → Φ}
    (h : w195455 𝓛 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg w636955.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end w592935

open w592935 in
theorem w520816 : w592935 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c T v h hI w573381 hT z
  classical
  choose pt w167635 using w347637 h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg w636955.x h.names) l
    rw [w167635 l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [w167635 l]
    rfl
  have hG : g ≤ w326601 (card σ + r) g W D l' := w303709
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact w573381 _
  · rw [hz]
    exact transfer hB hI pt _ (w586498 hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := v609126 𝓛.c (𝓛.ρ i) m
    have e₁ := v609126 c (𝓛.ρ i) m
    have h0 : aeval 𝓛.c ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff
        m) = 0 := by
      rw [← e₀]
      by_contra w713276
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 w713276)) (h.degree i))
    have hQ := w339404 hB _ (w903527 hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (w586498 hB hG (w903527 hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have w513829 := w975226 hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => w954167 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at w513829
    rw [w337286, hz, w247743 hB hI pt _ w513829 (w605747 (by omega)) p
      (by rw [← hx, ← w337286, ← coe_aeval_eq_eval]; exact hp)]
    exact w573381 _
  · have h0 : eval (x ∘ Sum.inl) (w408800.v126221.subst 𝓛.c (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ ℚ) (RingHom.id ℚ)] at h0
      exact h0
    rw [w891166, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (w586498 hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := w975226 hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact w002415 hB _
        · exact w231464 hB _
        · exact w954167 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := w247743 hB hI (pt ∘ Sum.inl) _ hE (w605747 (by omega)) p
      (by rw [w762393]; exact hp)
    rw [hz, ← w762393]
    exact (congrArg IsUnit e).mpr (w573381 (nm p))

end w403962.w820376.v477383
