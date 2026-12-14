import P.M41442
import P.M51896

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One w439130.V.w618655.w450958
open Fintype (card)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

namespace w864699

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : v963597 σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : w851305 σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev v286256 (𝓛 : v963597 σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (v115311 (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def v157218 (𝓛 : v963597 σ r) {S : Type} (d : 𝓛.γ → S) (w : w636955 (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    v286256 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (w238639 w) t)

open Classical in
def w418439 (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : v115311 (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (w238639 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def w824519 (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : v286256 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (w418439 𝒩 nm) (X ∘ .inr))

theorem w237559 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : w636955 ι s s' r' S)
    (k : v115311 ι s s' r') :
    w238639 (z.map f) k = f (w238639 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem w315759 (k : v115311 (σ ⊕ Fin r) s 𝓛.s r') :
    v992012 1 (w418439 𝒩 nm k) := by
  unfold w418439
  cases w238639 𝒩.name k with
  | none => exact w231464 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [w721313 _, w231464 1]

theorem w382425 (hn : ∀ k φ, w238639 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : v115311 (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (w418439 𝒩 nm k) =
        w238639 (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [w237559]
  unfold w418439
  cases hk : w238639 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem w992975 (hn : ∀ k φ, w238639 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (v286256 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (w824519 𝒩 nm) H) =
      aeval (v157218 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [w824519, v157218]
  · simp [w824519, v157218, w382425 hn]
  · simp [w824519, v157218]

theorem w303709 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ w326601 N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ w326601 N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ w326601 N g W D l' := by
  unfold w326601 w023100
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (v286256 𝓛 s r' Ξ) ℤ} (hP : v992012 b P) (hQ : v992012 b Q)
    (hb : 2 * (b + 1) ≤ w326601 (card σ + r) g W D l')
    (h0 : aeval (v157218 𝓛 c₀ (w426520 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (v157218 𝓛 c₀ (w426520 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (v157218 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (v157218 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : v992012 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ w996726 hP (w480969 hQ)
  have hS := w459499 hB (w824519 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [w721313 _, w315759 k, w721313 _]
  have := hI _ (w586498 (by rw [mul_one]; omega) hS) (by
    rw [w992975 h.named, h.names, map_sub, h0, sub_self])
  rw [w992975 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def w817967 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → v286256 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem w170445 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : w636955 (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (v157218 𝓛 d w t) (rename (w817967 j) P) = w021680 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem v757872 (h : w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : v992012 2 (if a = b then 1 else 0 : MvPolynomial (v286256 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using w191211 (σ := v286256 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 w231464 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (w248387 (w721313 _) (w721313 _)) hC (w303709 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [v157218, w238639, w426520, h.point.dual, hab, this]
      · simp [v157218, w238639, w426520, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [v157218, w238639] using h1

theorem v466447 (h : w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : v992012 g R) (col : κ → v115311 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, w021680 c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, w238639 (w426520 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, w021680 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * w238639 (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : w636955 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (v157218 𝓛 d w t) (∑ l, rename (w817967 (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, w021680 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * w238639 w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, w170445]
    rfl
  have hB := w418337 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    w248387 (w903527 (w954167 hR (.inr l))
        (w817967 (s := s) (r' := r') (Ξ := Ξ) j))
      (w248387 (w721313 (.inr (.inl (.inl (j l))) : v286256 𝓛 s r' Ξ))
          (w721313 (.inr (.inl (col l)) : v286256 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (w231464 _) (w303709 g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem v814383 (h : w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (w573381 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (v286256 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : w636955 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (v157218 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (w586498 (by omega) (w721313 _))
        (w586498 (by omega) (w975226 M fun _ _ => w721313 _))
    (w303709 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact w573381 (nm p)

end w864699

theorem w477998 : w864699 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI w573381
  refine ⟨fun a b => w864699.v757872 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    w864699.v814383 h hI w573381⟩
  · exact w864699.v466447 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact w864699.v466447 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.w717806 a).1 i) fun _ => rfl
  · exact w864699.v466447 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact w864699.v466447 h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.w717806 a).2 i hi) fun _ => rfl

end w439130.v274497.v827334

end

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.V.w214750.v126221 (subst)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

private theorem w900793 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem w734982 {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem w841541 {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem w164211 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = w021680 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = w021680 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w021680]
    · rintro (k | l) <;> simp [w021680]
  exact RingHom.congr_fun h P

private theorem w110377 {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem w376496 : w524929 := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (w605736 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => w734982 c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (w605736 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => w841541 c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact w900793 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact w900793 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, w164211]
      exact hA.zero i
  · intro v w573381 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact w573381 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, w110377] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have w557112 := hA.w746881
      rw [v882934, AlgHom.map_det] at w557112
      by_contra w713276
      refine w557112 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, w713276, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end w439130.v274497.v827334

end

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One
open Fintype (card)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

namespace w940377

private theorem w276559 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : w021680 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def w154686 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem w055500 (hB : w450958) (hIQ : w805625) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (w809109 : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (w213653 : q ∘ co = x)
    (hsym : ∀ f, v992012 e (num f) ∧ v992012 e (den f) ∧ w021680 (Sum.elim w809109 c') x (den f) ≠ 0 ∧
      w021680 (Sum.elim w809109 c') x (den f) * q (sym f) = w021680 (Sum.elim w809109 c') x (num f))
    (hunit : ∀ f, IsUnit (w021680 cS (v ∘ co) (den f)) ∧
      v (sym f) * w021680 cS (v ∘ co) (den f) = w021680 cS (v ∘ co) (num f))
    (w596255 : ∀ h, v992012 (2 * (m + 1) * (card Ψ * e + 1)) h → w021680 (Sum.elim w809109 c') x h = 0 →
      w021680 cS (v ∘ co) h = 0) :
    w482214 m (Sum.elim w809109 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim w809109 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← w276559, ← w276559]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← w276559, ← w276559, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← w276559] at h0 ⊢
      exact w596255 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim w809109 c') x) (q ∘ sym) ∘ w154686 =
      Sum.elim w809109 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun w213653 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ w154686 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : v992012 m (rename (w154686 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem w029338 (hB : w450958) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : v963597 σ r} {c₀ : 𝓛.γ → F} {𝒩 : w851305 σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (w604799 : w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (w213653 : q ∘ co = x)
    (w596255 : w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := w326601 (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, w326601]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → v992012 a P →
      v992012 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), v992012 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg w636955.x w604799.names) l
  have w329053 : q (co l) = x l := congrFun w213653 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact w329053.trans hx.symm
    have := w596255 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := w604799.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : v992012 m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : v992012 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have w081924 : v992012 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF w081924
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans w329053.symm)
    have := w596255 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end w940377

open w940377 in
theorem w152639 : w940377 := by
  intro hB hIQ hE hC w436837 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' w874362 x V A ν q num den co sym hM
    w213653 w604799 hsym S _ c T Θ v hI hP hT hunit w596255
  have w167572 := w055500 hB hIQ (w326601 (card σ + r) g W D l') e c₀ c' x
      (c ∘ w874362) q v co sym num den
    w213653 hsym hunit w596255
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (w029338 hB w604799 w213653 w167572 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ w874362 ∘ Sum.inl) T v w604799 w167572 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ w874362 ∘ Sum.inl) v w604799 w167572 hu,
    w436837 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ w874362 ∘ Sum.inl) v w604799 w167572 hu⟩

end w439130.v274497.v827334

end
