import P.M70909

section

noncomputable section
namespace w439130.V.v801307.w739217
open w357961 w357961.w560388.w846893 MvPolynomial

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem w283736 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem w317882 (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (w403962.w487073.v801307.specialize c P) = w403962.w002467 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w403962.w487073.v801307.specialize, w403962.w002467]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [w403962.w487073.v801307.specialize, w403962.w002467]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [w403962.w487073.v801307.specialize, w403962.w002467]

theorem w133095 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (w403962.w487073.v801307.specialize c P) = w403962.w002467 c y P := by
  exact w317882 (RingHom.id S) c y P

theorem w420577 (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (w403962.w487073.v801307.specialize c P) = w403962.w487073.v801307.specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w403962.w487073.v801307.specialize]
  | add P Q hP hQ => simp_all [w403962.w487073.v801307.specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [w403962.w487073.v801307.specialize]

theorem w377777 (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (w403962.w002467 c x P) = w403962.w002467 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w403962.w002467]
  | add P Q hP hQ => simp_all [w403962.w002467]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [w403962.w002467]

theorem w380003 (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    w403962.w487073.v801307.specialize c (rename (Sum.map id k) P) = rename k (w403962.w487073.v801307.specialize c P) := by
  simp only [w403962.w487073.v801307.specialize, aeval_rename, w283736]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem w071000 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    w403962.w487073.v801307.specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [w403962.w487073.v801307.specialize]
  | add P Q hP hQ => simp_all [w403962.w487073.v801307.specialize]
  | mul_X P i hP => simp_all [w403962.w487073.v801307.specialize]

end Substitution

section w988133
variable {γ α β σ μ R : Type} [CommRing R]

def w824710 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ w403962.w487073.v801307.w195809 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem w878584 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    w403962.w487073.v801307.specialize c (w824710 den num e u a E mon q) =
      w403962.w487073.v801307.w101214 (w403962.w487073.v801307.specialize c den) (fun l => w403962.w487073.v801307.specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : w403962.w487073.v801307.w195809 α β μ, w403962.w487073.v801307.specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ w403962.w487073.v801307.w195809 α β μ) ℤ) = X v := fun v => by
    simp [w403962.w487073.v801307.specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ w403962.w487073.v801307.w195809 α β μ) ℤ, w403962.w487073.v801307.specialize c (P - Q) = w403962.w487073.v801307.specialize c P - w403962.w487073.v801307.specialize c Q :=
    fun P Q => map_sub _ P Q
  have w081924 : ∀ P Q : MvPolynomial (γ ⊕ w403962.w487073.v801307.w195809 α β μ) ℤ, w403962.w487073.v801307.specialize c (P + Q) = w403962.w487073.v801307.specialize c P + w403962.w487073.v801307.specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ w403962.w487073.v801307.w195809 α β μ) ℤ, w403962.w487073.v801307.specialize c (P * Q) = w403962.w487073.v801307.specialize c P * w403962.w487073.v801307.specialize c Q :=
    fun P Q => map_mul _ P Q
  have w462571 : ∀ (P : MvPolynomial (γ ⊕ w403962.w487073.v801307.w195809 α β μ) ℤ) (m : ℕ), w403962.w487073.v801307.specialize c (P ^ m) = w403962.w487073.v801307.specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [w824710, w403962.w487073.v801307.w101214, hsub, hmul, hX, w380003]
  · cases b <;> simp only [w824710, w403962.w487073.v801307.w101214, hsub, hmul, w462571, hX, w380003]
  · simp only [w824710, w403962.w487073.v801307.w101214, hsub, w081924, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ w403962.w487073.v801307.w195809 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      w071000]
    simp

def w575590 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : w403962.w487073.v801307.w195809 α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem w621375 (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (w575590 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (w403962.w487073.v801307.w101214 den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [w403962.w487073.v801307.w101214, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [w403962.w487073.v801307.w101214, eval_rename, w575590, Function.comp_def]
  · simp [w403962.w487073.v801307.w101214, eval_rename, w575590, Function.comp_def]

end w988133

end w439130.V.v801307.w739217
