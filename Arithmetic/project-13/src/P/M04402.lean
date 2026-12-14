import P.M25236
import P.M51896

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V.w618655 w439130.V.w618655.w450958
open Fintype (card)

namespace w344055

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def w149695 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem w540313 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem w988879 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, w672789] at hγ
  have h := w663916 _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem w634712 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, w526300 ((split P).coeff β) ≤ w526300 P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (w097468 Sum.swap P)
  unfold w526300
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, w672789]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, w672789] at h
        exact mem_support_iff.mpr h

theorem w317928 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, v992012 e (num f) ∧ v992012 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : v992012 g P) :
    v992012 (g + card Ψ * (g * e)) (w149695 g num den P) := by
  have w220495 : ∀ β ∈ (split P).support,
      v992012 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := w524220 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := w248387 (w266155 (hnd f).1 (β f)) (w266155 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((w988879 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, v992012 g ((split P).coeff β) := fun β =>
    w887712 (w903527 hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (w220495 β hβ).1)
  · change w526300 _ ≤ _
    calc w526300 (w149695 g num den P)
        ≤ ∑ β ∈ (split P).support, w526300 ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (w856059 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (w748342 _ _).trans (Nat.mul_le_mul_left _ (w220495 β hβ).2))
      _ ≤ w526300 P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (w634712 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem w081013 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (w149695 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← w540313, eval₂_eq', w149695, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((w988879 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end w344055

open w344055 in
theorem w975100 : w344055 := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ w307765
  choose num den hnum hden w713276 hrel using hq
  have hnd : ∀ f, v992012 e (num f) ∧ v992012 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => w713276 f)
  refine ⟨w149695 g num den P, w149695 g num den Q, w586498 hsize (w317928 hnd hP),
    w586498 hsize (w317928 hnd hQ), ?_, ?_⟩
  · rw [w081013 w q hrel hQ.1]
    exact mul_ne_zero hD w307765
  · rw [w081013 w q hrel hQ.1, w081013 w q hrel hP.1]
    field_simp

end w439130.v262029.w988133.v477383

end

end

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V.w618655 w439130.V.w618655.w450958
open Fintype (card)

namespace w805625

variable {τ Ψ : Type} [Fintype Ψ]

def w149695 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem w572795 {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem w081013 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (w149695 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [w149695, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (w663916 h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [w572795, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem w221640 {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : v992012 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change w526300 _ ≤ _
    rw [w289370]
    simpa using Nat.one_le_two_pow

theorem w037989 {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : v992012 e num)
    (hd : v992012 e den)
    (hk : k ≤ g) : v992012 (g * e) (num ^ k * den ^ (g - k)) := by
  have := w248387 (w266155 hn k) (w266155 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem w567050 {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, v992012 G (T a)) :
    v992012 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change w526300 _ ≤ _
    have w220495 : ∀ a ∈ s, w526300 (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (w748342 _ _).trans ?_
      rw [C_apply, w289370]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc w526300 (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (w856059 _ _).trans (Finset.sum_le_sum w220495)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem w317928 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, v992012 e (num f) ∧ v992012 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : v992012 g h) :
    v992012 (g + (g + card Ψ * (g * e))) (w149695 g num den h) := by
  refine w567050 h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    w248387 (w221640 hh.1 ha) ?_
  have := w524220 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      w037989 (hnd f).1 (hnd f).2 ((w663916 h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end w805625

theorem w444820 : w805625 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw w596255 h hh h0
  have hK := w805625.w081013 num den hh.1 y q fun f => (hy f).2
  have hS := w805625.w081013 num den hh.1 w q' fun f => (hw f).2
  have hB : v992012 (2 * (g + 1) * (card Ψ * e + 1)) (w805625.w149695 g num den h) :=
    w586498 (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (w805625.w317928 num den hnd hh)
  have h1 := w596255 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end w439130.v262029.w988133.v477383

end

end

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open w439130.One

namespace w613565
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem w765631 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem w245046 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    v015178 (M.map f) τ i l = f (v015178 M τ i l) :=
  w765631 f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : w289150 σ s s' r)
  (z : w636955 (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem w635571 : κ.w382262 (z.map f) = (κ.w382262 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [w289150.w382262, w636955.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem w586248 (i : Fin (s + r + 1)) : κ.v408170 (z.map f) i = f (κ.v408170 z i) := by
  unfold w289150.v408170
  rw [w635571, w765631]

omit [Fintype σ] [DecidableEq σ] in
theorem w544951 : κ.v929462 (z.map f) = f (κ.v929462 z) := by
  unfold w289150.v929462
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem w124579 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem w170181 (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [w636955.map]

end w613565

open w613565 in
theorem w325973 : w613565 := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨w586248 f κ z, w544951 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [w289150.v493246, w124579, w586248, w544951, w635571, w245046, w170181, w765631,
          apply_ite f, map_ofNat]
  · simp [w289150.w464261, w124579, w586248, map_prod]

end w439130.v262029.w988133.v477383

end

end

namespace w439130.v262029.w988133.v477383
open w439130.One
open Fintype (card)

namespace w103119

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def v249773 (κ : w289150 σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem w567890 : Function.Injective (v249773 : w289150 σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [v249773, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def w415649 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem w936243 {W : ℕ} {κ : w289150 σ s s' r} (h : κ.w225876 W) :
    v249773 κ ∈ w415649 σ s s' r W := by
  simp only [w415649, v249773, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem w120720 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem w518965 (W : ℕ) : (w415649 σ s s' r W).card ≤ w410924 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have w581741 : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, w581741, Finset.prod_const, Finset.card_univ, hN]
  simp only [w415649, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := w120720 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold w410924
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end w103119

open w103119 in
theorem w071665 : w103119 := by
  intro σ _ _ s s' r W
  have hsub : v249773 '' {κ : w289150 σ s s' r | κ.w225876 W} ⊆ ↑(w415649 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact w936243 hκ
  have hinj : Set.InjOn v249773 {κ : w289150 σ s s' r | κ.w225876 W} := w567890.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (v249773 '' {κ : w289150 σ s s' r | κ.w225876 W}).ncard ≤
        (↑(w415649 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (w415649 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ w410924 (card σ + r) s' W := w518965 W

end w439130.v262029.w988133.v477383
