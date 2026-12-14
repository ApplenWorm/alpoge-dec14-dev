import P.M52375
import P.M66836

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328 w820376.w552837
open Fintype (card)

namespace w864699

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : v963597 σ r}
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
  | none => exact w408800.v483322.w450958.w231464 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [w408800.v483322.w450958.w721313 _, w408800.v483322.w450958.w231464 1]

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

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : w195455 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (v286256 𝓛 s r' Ξ) ℤ} (hP : v992012 b P) (hQ : v992012 b Q)
    (hb : 2 * (b + 1) ≤ w326601 (card σ + r) g W D l')
    (h0 : aeval (v157218 𝓛 𝓛.c (w426520 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (v157218 𝓛 𝓛.c (w426520 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (v157218 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (v157218 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : v992012 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸
      w408800.v483322.w450958.w996726 hP (w408800.v483322.w450958.w480969 hQ)
  have hS := w408800.v483322.w450958.w459499 hB (w824519 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [w408800.v483322.w450958.w721313 _, w315759 k,
        w408800.v483322.w450958.w721313 _]
  have := hI _ (w408800.v483322.w450958.w586498 (by rw [mul_one]; omega) hS) (by
    rw [w992975 h.named, h.names, map_sub, h0, sub_self])
  rw [w992975 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def w817967 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → v286256 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem w170445 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : w636955 (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (v157218 𝓛 d w t) (rename (w817967 j) P) = w002467 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem v757872 (h : w195455 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
      (.inl (𝒩.ε b)) a = if a = b then 1 else 0 := by
  have hC : v992012 2 (if a = b then 1 else 0 : MvPolynomial (v286256 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using w408800.v483322.w450958.w191211 (σ := v286256 𝓛 s r' Ξ)
                 (g := 2) (m := 1) (by norm_num),
                 w408800.v483322.w450958.w231464 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w721313 _)
        (w408800.v483322.w450958.w721313 _)) hC (w303709 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [v157218, w238639, w426520, h.point.dual, hab, this]
      · simp [v157218, w238639, w426520, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [v157218, w238639] using h1

theorem v466447 (h : w195455 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : v992012 g R) (col : κ → v115311 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, w002467 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, w238639 (w426520 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, w002467 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * w238639 (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : w636955 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (v157218 𝓛 d w t)
        (∑ l, rename (w817967 (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
            (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, w002467 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * w238639 w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, w170445]
    rfl
  have hB := w408800.v483322.w450958.w418337 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w903527
        (w408800.v483322.w450958.w954167 hR (.inr l))
        (w817967 (s := s) (r' := r') (Ξ := Ξ) j))
      (w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w721313 (.inr
          (.inl (.inl (j l))) : v286256 𝓛 s r' Ξ))
          (w408800.v483322.w450958.w721313 (.inr (.inl (col l)) : v286256 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (w408800.v483322.w450958.w231464 _) (w303709 g W D l'
      hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem v814383 (h : w195455 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (w573381 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (v286256 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : w636955 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (v157218 𝓛 d w t) M.det =
          (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (w408800.v483322.w450958.w586498
        (by omega) (w408800.v483322.w450958.w721313 _))
        (w408800.v483322.w450958.w586498
            (by omega) (w408800.v483322.w450958.w975226 M fun _ _ =>
                w408800.v483322.w450958.w721313 _))
    (w303709 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact w573381 (nm p)

end w864699

theorem w477998 : w864699 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI w573381
  refine ⟨fun a b => w864699.v757872 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i hi => ?_, w864699.v814383 h hI w573381⟩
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

end w403962.w820376.v477383
