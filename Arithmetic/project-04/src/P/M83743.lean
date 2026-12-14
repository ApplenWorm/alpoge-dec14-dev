import P.M39371
import P.M37035
import P.M88644

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial w439130.V.w618655 w374723

section
variable {n : ℕ} {G : ℕ → ℕ}

private lemma w799702 (hg : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hg.2 b)

private lemma w496146 (hg : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hg.1.iterate i hb).trans (monotone_nat_of_le_succ (f := fun k => G^[k] b') (fun k => by
    simp only [Function.iterate_succ_apply']
    exact (Nat.le_add_right _ 2).trans (w799702 hg _)) hij)

private lemma w534035 (hg : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hg.1 hx

private lemma w837612 (hg : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hg.2 m)
  refine ⟨le_trans ?_ h2, le_trans ?_ h2, ((Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hg.2 m)⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private lemma w480969 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 h

private lemma w996726 {σ : Type} {g : ℕ} {P P' : MvPolynomial σ ℤ} (h : v992012 g P) (h' : v992012 g P') :
    v992012 (g + 1) (P + P') :=
  (w951798 σ σ g g P P').2.2.2.2.2.1 h h'

private lemma w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 i

private lemma w266155 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 h k

private lemma w954167 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.1 h i

private lemma w459499 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) :=
  (w951798 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 h f hf

private lemma w968506 {ι K : Type} [CommRing K] {g g' : ℕ} {y : ι → K} {u : K} (h : g ≤ g')
    (hu : w854558 g y u) : w854558 g' y u :=
  let ⟨H, hH, hb, hz⟩ := hu
  ⟨H, hH, w586498 h hb, hz⟩

private lemma w385598 {ι K : Type} [CommRing K] (y : ι → K) (l : ι) : w854558 2 y (y l) := by
  refine ⟨X none + -X (some l), fun h => ?_, w996726 (w721313 none) (w480969 (w721313 (some l))), ?_⟩
  · have := congrArg (eval fun o : Option ι => if o = none then (1 : ℤ) else 0) h
    simp at this
  · simp

private lemma w175912 {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.w597018 z e') : X.w597018 z e :=
  fun f hf => hz f (w968506 h hf)

private lemma w555006 {K E : Type} [Field K] [Field E] (z : w267866 K E) : z.val 0 = 0 := by
  unfold w267866.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private lemma w666759 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.v074912 s) : Q.v074912 s' :=
  ⟨hQ.1.trans h, fun i => ⟨w586498 h (hQ.2 i).1,
    fun S => ⟨w586498 h ((hQ.2 i).2 S).1, w586498 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma w104209 {K M σ : Type} [CommRing K] [CommRing M] (ρ : K →+* M) (u : σ → K)
    (P : MvPolynomial σ ℤ) : ρ (aeval u P) = aeval (ρ ∘ u) P :=
  comp_aeval_apply u ρ.toIntAlgHom P

private lemma v536524 {K M : Type} (θ : K → M) (u : K) (t : Fin n → K) :
    (fun o : Option (Fin n) => o.elim (θ u) (θ ∘ t)) = θ ∘ fun o => o.elim u t := by
  funext o
  cases o <;> rfl

private def w523590.w328027 (X : w523590 n) : w198150 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma w895456 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) {x : Fin Q.N → K}
    (h : Q.w884527 x) : Q.w884527 (ρ ∘ x) := by
  obtain ⟨h0, l, hl⟩ := h
  exact ⟨fun i => by rw [← w104209, h0 i, map_zero], l, by rw [← w104209]; exact (map_ne_zero ρ).2 hl⟩

private lemma w608000 {K M : Type} [Field K] [Field M] (ρ : K →+* M) {u : K} {t : Fin n → K}
    {P : MvPolynomial (Option (Fin n)) ℤ} (h0 : aeval (fun o : Option (Fin n) => o.elim u t) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u t) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) (pderiv none P) ≠ 0 := by
  rw [v536524, ← w104209, ← w104209, h0, map_zero]
  exact ⟨rfl, (map_ne_zero ρ).2 h1⟩

private lemma w921950 (hV : w189488 G) {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {g : ℕ} (hn : n ≤ g)
    (hz : X.w597018 z (G g)) {ι : Type} [Fintype ι] {w : ι → X.K} (hw : ∀ i, w854558 g X.τ (w i))
    (p : MvPolynomial ι ℤ) :
    z.val (aeval w p) = aeval (z.val ∘ w) p ∧ (v992012 g p → aeval (z.val ∘ w) p = 0 → aeval w p = 0) :=
  ((hV g n X E z hn hz).2.2 ι w hw).1 p

private lemma w241732 (hV : w189488 G) {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {g : ℕ}
    (hn : n ≤ 2 * g) (h2 : 2 ≤ 2 * g) (hz : X.w597018 z (G (2 * g))) {u : X.K} (hu : w854558 (2 * g) X.τ u)
    {P : MvPolynomial (Option (Fin n)) ℤ} (hP : v992012 g P)
    (h0 : aeval (fun o : Option (Fin n) => o.elim u X.τ) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u X.τ) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
  have hw : ∀ o : Option (Fin n), w854558 (2 * g) X.τ (o.elim u X.τ) := by
    rintro (_ | l)
    · exact hu
    · exact w968506 h2 (w385598 X.τ l)
  rw [v536524]
  refine ⟨by rw [← (w921950 hV hn hz hw P).1, h0, w555006], fun h => h1 ?_⟩
  exact (w921950 hV hn hz hw _).2 (w954167 hP none) h

private lemma w337702 (hS : w080735 G) {Q : System} {X : w523590 n} {M : Type} [Field M]
    [CharZero M] (θ : X.K → M) (x : Fin Q.N → X.K) {g s₁ : ℕ} (hQ : Q.v074912 g) (hL : Q.v602443) (hn : n ≤ g)
    (w167635 : Q.w884527 (θ ∘ x))
    (w817391 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, v992012 g P ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) (pderiv none P) ≠ 0)
    (hg : G g ≤ s₁) (hlift : ∀ y, w854558 s₁ (θ ∘ X.τ) y → ∃ a, w854558 s₁ X.τ a ∧ θ a = y)
    {S : Fin Q.r} {b : Fin Q.N ⊕ Fin Q.A → M} (hb : Q.w869807 (θ ∘ x) S b) :
    ∃ c : Fin Q.N ⊕ Fin Q.A → X.K, (∀ l, w854558 s₁ X.τ (c l)) ∧ θ ∘ c = b := by
  have hsize := hS g n Q M (θ ∘ X.τ) (θ ∘ x) hQ hL hn w167635 w817391 S b hb
  choose c hc hθ using fun l => hlift (b l) (w968506 hg (hsize l))
  exact ⟨c, hc, funext hθ⟩

private lemma w913565 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) (x : Fin Q.N → K)
    {S : Fin Q.r} {c : Fin Q.N ⊕ Fin Q.A → K} {b : Fin Q.N ⊕ Fin Q.A → M} (hc : ρ ∘ c = b)
    (h : Q.w869807 (ρ ∘ x) S b) : Q.w869807 x S c := by
  intro i
  apply ρ.injective
  rw [w104209, map_zero, Sum.comp_elim, hc]
  exact h i

private lemma w326862 {K M : Type} {N A r : ℕ} (θ : K → M) (w : Fin r × (Fin N → M)) {b : Fin A → M}
    {c : Fin N ⊕ Fin A → K} (hc : θ ∘ c = Sum.elim w.2 b) : w = (w.1, θ ∘ (c ∘ Sum.inl)) :=
  Prod.ext rfl (funext fun p => (congrFun hc (Sum.inl p)).symm)

private lemma v263823 {K M : Type} [Field K] [Field M] [IsAlgClosed M] (ρ : K →+* M) {t : Fin n → K} {u : K}
    {g k : ℕ} (hk : 0 < k) (hu : w854558 g t u) : ∃ y : M, y ^ k = ρ u ∧ w854558 (g + g * k) (ρ ∘ t) y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) hk
  obtain ⟨H, hH, hb, hz⟩ := hu
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hf : ∀ {R : Type} [CommRing R] (v : R) (t' : Fin n → R),
      aeval (fun o : Option (Fin n) => o.elim v t') (aeval f H) =
        aeval (fun o : Option (Fin n) => o.elim (v ^ k) t') H := by
    intro R _ v t'
    rw [comp_aeval_apply]
    exact congrArg (fun φ : Option (Fin n) → R => aeval φ H) (funext fun o => by cases o <;> simp [f])
  refine ⟨y, hy, aeval f H, fun h => hH ?_, w459499 hb f ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((v none : ℤ) : ℂ) hk
    have h' := hf c fun l => ((v (some l) : ℤ) : ℂ)
    rw [h, map_zero, hc] at h'
    have w573381 : (fun o : Option (Fin n) => o.elim ((v none : ℤ) : ℂ) fun l => ((v (some l) : ℤ) : ℂ)) =
        (Int.castRingHom ℂ) ∘ v := by
      funext o
      cases o <;> rfl
    rw [w573381, ← w104209] at h'
    rw [map_zero, ← coe_aeval_eq_eval]
    have h'' := h'.symm
    rw [eq_intCast] at h''
    exact_mod_cast h''
  · rintro (_ | l)
    · simpa [f] using w266155 (w721313 (none : Option (Fin n))) k
    · exact w586498 hk (w721313 _)
  · rw [hf, hy, v536524, ← w104209, hz, map_zero]

private lemma w351013 {K : Type} {N r : ℕ} {T : Set K} (hT : T.Finite) {F : Set (Fin r × (Fin N → K))}
    (hF : ∀ w ∈ F, ∀ p, w.2 p ∈ T) : F.encard ≤ ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
  classical
  let B : Finset (Fin r × (Fin N → K)) := Finset.univ ×ˢ Fintype.piFinset fun _ => hT.toFinset
  have hsub : F ⊆ (B : Set (Fin r × (Fin N → K))) := by
    intro w hw
    simp only [B, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact hF w hw
  calc F.encard ≤ (B : Set (Fin r × (Fin N → K))).encard := Set.encard_le_encard hsub
    _ = ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.ncard_eq_toFinset_card T hT]
      simp [B, Finset.card_product, Fintype.card_piFinset]
end

theorem w655503 : w489669 := by
  intro G G' hG w712974 hC hV hS s
  have hg := hG.1
  have w571671 : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => w496146 hg h le_rfl
  have hs : ∀ i, s ≤ G^[i] s := fun i => w571671 (Nat.zero_le i)
  have hsG : s + 2 ≤ G s := w799702 hg s
  have hlift : ∀ {i y : ℕ}, y ≤ G^[i] s → i ≤ 99 → y ≤ G' s := fun h hi => (h.trans (w571671 hi)).trans (hG.2 s)
  refine ⟨G^[4] s, ?_, hlift le_rfl (by norm_num), ?_⟩
  · have w428469 : G^[1] s ≤ G^[4] s := w571671 (by norm_num)
    change s + 2 ≤ G^[1] s at hsG
    omega
  intro n Q X E _ _ z x hQ hL hn hx hgen w652770 w475613 w167635
  have w728969 : ∀ {e : ℕ}, e ≤ G^[5] s → X.w597018 z e := fun h => w175912 (hlift h (by norm_num)) hgen
  have hN : Q.N ≤ s := hx.1
  have hxs : ∀ p, w854558 s X.τ (x p) := hx.2
  have hQs : 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s := hQ.1
  have w119071 : 2 * G s ≤ G^[2] s := by
    have := (w837612 hg (i := 1) (b := s) (x := G s) (y := G s) le_rfl le_rfl).1
    simpa [two_mul] using this
  have w633919 : G (G s) ≤ G^[4] s := w571671 (i := 2) (by norm_num)
  have hVs := w921950 hV hn (w728969 (w571671 (i := 1) (by norm_num))) hxs
  have w435046 : Q.w884527 x := by
    obtain ⟨h0, l, hl⟩ := w167635
    refine ⟨fun i => (hVs (Q.eqn i)).2 (hQ.2 i).1 (h0 i), l, fun h => hl ?_⟩
    rw [← (hVs _).1, h, w555006]
  have w817391 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, v992012 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) (pderiv none P) ≠ 0 :=
    fun p => w712974.2.2.2.2.2.2.1 X.w328027 s (x p) (hxs p)
  have w195309 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, v992012 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
    intro p
    obtain ⟨P, hb, h0, h1⟩ := w817391 p
    exact ⟨P, hb, w241732 hV (by omega) (by omega)
      (w728969 ((w534035 hg w119071).trans (w571671 (by norm_num)))) (w968506 (by omega) (hxs p)) hb h0 h1⟩
  have w180066 : Q.v074912 (G s) := w666759 (by omega) hQ
  have w396298 : n ≤ G s := by omega
  have w365541 : ∀ S c, Q.w869807 x S c → ∀ l, w854558 (G^[2] s) X.τ (c l) :=
    fun S c h => hS (G s) n Q X.K X.τ x w180066 hL w396298 w435046 w817391 S c h
  refine ⟨w435046, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := w337702 hS ρ x w180066 hL w396298 (w895456 ρ w435046)
      (fun p => let ⟨P, hP, h0, h1⟩ := w817391 p; ⟨P, hP, w608000 ρ h0 h1⟩) w633919
      (fun y hy => w652770 L' ρ y hy) hb
    refine ⟨(w.1, c ∘ Sum.inl), ⟨c ∘ Sum.inr, ?_⟩, w326862 ρ w hc⟩
    exact w913565 ρ x (by rw [Sum.elim_comp_inl_inr]; exact hc) hb
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := w337702 hS (ρ ∘ z.val) x w180066 hL w396298 (w895456 ρ w167635)
      (fun p => let ⟨P, hP, h0, h1⟩ := w195309 p; ⟨P, hP, w608000 ρ h0 h1⟩) w633919
      (fun y hy => w475613 L' ρ y hy) hb
    refine ⟨(w.1, z.val ∘ (c ∘ Sum.inl)), ⟨z.val ∘ (c ∘ Sum.inr), ?_⟩, w326862 (ρ ∘ z.val) w hc⟩
    refine w913565 ρ (z.val ∘ x) ?_ hb
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
    exact hc
  ·
    have hn2 : Fintype.card X.w328027.τ ≤ G^[2] s := by
      show Fintype.card (Fin n) ≤ G^[2] s
      rw [Fintype.card_fin]; exact hn.trans (hs 2)
    obtain ⟨hfin, hcard⟩ := hC X.w328027 (G^[2] s) hn2
    refine (w351013 hfin fun w hw p => ?_).trans ?_
    · obtain ⟨b, hb⟩ := hw
      exact w365541 w.1 _ hb (Sum.inl p)
    have h3 : G (G^[2] s) ≤ G^[3] s := w534035 hg le_rfl
    have w462571 : {f | w854558 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G^[4] s :=
      (Nat.pow_le_pow_left (hcard.trans h3) _).trans (w837612 hg le_rfl (hN.trans (hs 3))).2.2
    have hmul : Q.r * {f | w854558 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G' s :=
      hlift (w837612 hg (i := 4) ((by omega : Q.r ≤ s).trans (hs 4)) w462571).2.1 (by norm_num)
    exact_mod_cast hmul
  ·
    ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, hcs, hc⟩ := w337702 hS z.val x w180066 hL w396298 w167635 w195309 w633919
        (fun y hy => w475613 E (RingHom.id E) y hy) hb
      refine ⟨(S, c ∘ Sum.inl), ⟨c ∘ Sum.inr, fun i => ?_⟩, (w326862 z.val (S, w) hc).symm⟩
      have hw : ∀ l, w854558 (G^[4] s) X.τ (Sum.elim x c l) := by
        rintro (p | l)
        · exact w968506 (hs 4) (hxs p)
        · exact hcs l
      have hV4 := w921950 hV (hn.trans (hs 4)) (w728969 (w534035 hg le_rfl)) hw (Q.w333840 S i)
      rw [Sum.elim_comp_inl_inr]
      refine hV4.2 (w586498 (hs 4) ((hQ.2 i).2 S).1) ?_
      rw [Sum.comp_elim, hc]
      exact hb i
    · rintro ⟨⟨S', w'⟩, ⟨b, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨z.val ∘ b, fun i => ?_⟩
      have hw : ∀ l, w854558 (G^[2] s) X.τ (Sum.elim x (Sum.elim w' b) l) := by
        rintro (p | l)
        · exact w968506 (hs 2) (hxs p)
        · exact w365541 S' _ hb l
      have hV2 := w921950 hV (hn.trans (hs 2)) (w728969 ((w534035 hg (i := 2) le_rfl).trans (w571671 (by norm_num)))) hw
        (Q.w333840 S' i)
      simp only [Sum.comp_elim] at hV2
      rw [← hV2.1, hb i, w555006]
  ·
    rintro w ⟨b, hb⟩
    have hw : ∀ p, w854558 (G^[2] s) X.τ (w.2 p) := fun p => w365541 w.1 _ hb (Sum.inl p)
    refine ⟨⟨hN.trans (hs 4), fun p => w968506 (w571671 (by norm_num)) (hw p)⟩, ?_⟩
    intro p hp
    have hpos : 0 < Q.wt p := hL.weights.2.2 p hp
    have hdvd : Q.wt p ∣ (Q.W : ℤ) := hL.weights.2.1 p hpos.ne'
    have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by have := hL.weights.1; omega) hdvd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.wt p = k := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have w532320 : 0 < k := by omega
    have w099518 : k ≤ G^[2] s := (by omega : k ≤ s).trans (hs 2)
    let ρ := algebraMap X.K (AlgebraicClosure X.K)
    obtain ⟨y, hy, w336925⟩ := v263823 ρ w532320 (hw p)
    have w062960 : G^[2] s * k ≤ G^[3] s := (w837612 hg (i := 2) le_rfl w099518).2.1
    have hbound : G^[2] s + G^[2] s * k ≤ G^[4] s := (w837612 hg (i := 3) (w571671 (by norm_num)) w062960).1
    obtain ⟨a, ha, w538380⟩ := w652770 (AlgebraicClosure X.K) ρ y (w968506 hbound w336925)
    refine ⟨a, ha, ?_⟩
    rw [hk, zpow_natCast]
    apply ρ.injective
    rw [map_pow]
    exact (congrArg (· ^ k) w538380).trans hy

end w439130.w705092.Cone
