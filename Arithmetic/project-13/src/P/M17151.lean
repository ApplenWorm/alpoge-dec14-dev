import P.M41442

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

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
    w021680 c y P = aeval (Sum.elim c y) P := by
  simp [w021680, aeval_def, algebraMap_int_eq]

theorem w385572 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        w021680 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, w276559, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : w450958) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : w482214 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : v992012 G P) (h0 : w021680 c₀ (q ∘ pt) P = 0) :
    w021680 c (v ∘ pt) P = 0 := by
  rw [← w385572]
  exact hI _ (w903527 hB _ hP) (by rw [w385572]; exact h0)

theorem w247743 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : w450958) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : w482214 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : v992012 B P) (w489823 : B + 2 ≤ G) (p : Ξ)
    (hp : q p = w021680 c₀ (q ∘ pt) P) : w021680 c (v ∘ pt) P = v p := by
  have hb : v992012 (B + 1) (rename (Sum.map id pt) P) :=
    w903527 hB _ (w586498 hB (by omega) hP)
  have hX : v992012 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    w480969 hB (w586498 hB (by omega) (w721313 hB _))
  have h := hI _ (w586498 hB w489823 (w996726 hB hb hX)) (by
    rw [map_add, map_neg, w385572, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, w385572, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem w045399 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem v609126 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [w045399, coeff_map]
  rfl

theorem w891166 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = w021680 c y P := by
  rw [w276559]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem w021125 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem w337286 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (v882934 fun i => subst c (ρ i)) =
      w021680 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (v882934 fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [v882934, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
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
    w021680 c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
        (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else w021680 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem w347637 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : v963597 σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : w851305 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F}
    {nm : Ξ → Φ}
    (h : w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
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
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI w573381 hT z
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
    have e₀ := v609126 c₀ (𝓛.ρ i) m
    have e₁ := v609126 c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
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
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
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

end w439130.v274497.v827334

end

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

namespace w442852

theorem w276559 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x P = aeval (Sum.elim c x) P := by
  rw [w021680, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem w164211 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem w021125 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem w349370 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [w021125, w164211]

theorem w326829 (hB : w450958) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : w913216 g w y) : w913216 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem w231464 (hB : w450958) {τ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem w954167 (hB : w450958) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : v992012 g P) (i : τ) :
    v992012 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem w903527 (hB : w450958) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : v992012 g P)
    (f : τ → τ') : v992012 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem w796358 (hB : w450958) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    v992012 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact w231464 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : v963597 σ r) {c₀ : 𝓛.γ → F}

def w265989 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def w573722 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def w237255 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def w934174 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem w454819 {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (w552858 : w588642 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with w513829
  have w557112 : J.det ≠ 0 := by
    have h := w552858.w746881
    rw [v882934, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [w513829, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [w349370]
  have w573381 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, w513829, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero w557112 w573381
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem w277150 (hB : w450958) {g : ℕ} (hS : 𝓛.v074912 g) (a l : σ ⊕ Fin r) :
    v992012 (2 * g) (w265989 𝓛 a l) := by
  rcases a with j | i
  · simp only [w265989, Matrix.of_apply, Sum.elim_inl]
    exact w796358 hB _ _
  · exact w954167 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem w603121 (hB : w450958) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    v992012 (2 * g) (w573722 𝓛 i a) := by
  rcases a with j | i'
  · exact w796358 hB _ _
  · exact w231464 hB _

omit [Fintype σ] in
theorem w063583 (hB : w450958) {g : ℕ} (hS : 𝓛.v074912 g) (a l : σ ⊕ Fin r) :
    v992012 (2 * g) (w237255 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [w237255, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact w796358 hB _ _
    · simp only [w237255, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact w903527 hB (w954167 hB (hS.2.1 j) (.inr l')) _
      · exact w231464 hB _
  · exact w954167 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem w925785 (hB : w450958) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    v992012 (2 * g) (w934174 𝓛 k a) := by
  rcases a with j | i'
  · exact w796358 hB _ _
  · exact w231464 hB _

theorem w529399 (w552858 : w588642 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (w265989 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (w573722 𝓛 i a) := by
  rcases a with j | i'
  · simp [w265989, w573722, apply_ite, w552858.dual i j]
  · simpa [w265989, w573722, w276559] using w552858.tangent i i'

theorem w477257 (w552858 : w588642 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (w265989 𝓛 a l) * u l = 0) : u = 0 := by
  refine w454819 𝓛 w552858 u (fun j => ?_) (fun i => ?_)
  · simpa [w265989, apply_ite] using hu (.inl j)
  · simpa only [w265989, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem w312213 (w552858 : w588642 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (w237255 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (w934174 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [w237255, w934174, apply_ite, w552858.w108307 k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have w713276 : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (w552858.w717806 k).2 j hj
      simp only [w276559] at h
      simp only [w237255, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [w934174, w713276, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [w237255, w934174, w276559] using (w552858.w717806 k).1 i'

theorem w859969 (w552858 : w588642 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (w237255 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine w552858.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [w237255, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [w237255, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
          Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename,
            Sum.elim_comp_map] at h
      simp only [w349370, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact w454819 𝓛 w552858 u (fun j => congrFun hσ j)
    (fun i => by simpa only [w237255, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end w442852

open w442852 in
theorem w780225 : w442852 := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS w552858 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      w023100 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, w023100]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact w326829 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (w265989 𝓛)
        (w573722 𝓛 i)
      (V i) (w277150 hB hS) (w603121 hB g i) (w477257 w552858)
          (w529399 w552858 i) l)
  · exact w326829 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (w237255 𝓛)
        (w934174 𝓛 k)
      (A k) (w063583 hB hS) (w925785 hB g k) (w859969 w552858)
          (w312213 w552858 k) l)

end w439130.v274497.v827334

end
