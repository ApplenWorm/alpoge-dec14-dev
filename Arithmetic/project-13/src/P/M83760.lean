import P.M04379

noncomputable section
namespace w439130.v274497.w205963
open MvPolynomial w439130.V
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [CommRing k]

theorem w276559 {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x P = aeval (Sum.elim c x) P := by
  rw [w021680, aeval_def, algebraMap_int_eq]
  rfl

theorem w922060 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem w266774 {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m,
        aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section w806029
variable {γ ι : Type} [Fintype ι]

def w012267 (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, w021680 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem w234530 (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    w012267 c x w (P - Q) = w012267 c x w P - w012267 c x w Q := by
  simp [w012267, sub_mul, Finset.sum_sub_distrib]

theorem w897459 : w012267 c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [w012267]

theorem w605689 (g : γ) : w012267 c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [w012267, pderiv_X]

theorem w805932 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    w012267 c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l,
        aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, w276559, aeval_rename]
  rfl

theorem w235620 {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    w012267 c x w (aeval Φ P) = ∑ m, aeval (fun n => w021680 c x (Φ n))
        (pderiv m P) * w012267 c x w (Φ m) := by
  simp only [w012267, w266774, map_sum, map_mul, w276559, w922060,
      Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end w806029

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem w164211 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) =
    w021680 c x P := by
  rw [subst, w276559]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem w021125 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr,
          smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end w439130.v274497.w205963

end

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.v274497.w205963
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : v963597 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev w286111 : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev w689974 : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (w689974 a ξ) := Fintype.ofFinite _

abbrev v262029 : Type := w286111 𝓛 ⊕ (Unit ⊕ w689974 a ξ)

abbrev v301926 : ℕ := Fintype.card (v262029 𝓛 a ξ)

def v842903 : Fin (v301926 𝓛 a ξ) ≃ v262029 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev w067722 : Type := Fin 𝓛.s ⊕ Fin (v301926 𝓛 a ξ)

variable {𝓛} in
def w406231 {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem w696161 {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (w406231 h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem w976230 (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e :=
  Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem w848253 (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem w799730 (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def w149666 (δ : v262029 𝓛 a ξ) : MvPolynomial (w067722 𝓛 a ξ) ℤ := X (.inr ((v842903 𝓛 a ξ).symm δ))

def v724479 (l : Fin d) : MvPolynomial (w067722 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (w406231 h)) else w149666 𝓛 a ξ
      (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem w834806 (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : w406231 h = j :=
  𝓛.e.injective (w696161 h)

theorem w071937 (j : Fin 𝓛.s) : v724479 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [v724479, w976230, ↓reduceDIte, w834806]

theorem w455121 (u : w286111 𝓛) : v724479 𝓛 a ξ u.1 =
    w149666 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [v724479, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ w067722 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (v724479 𝓛 a ξ l)) P

def w215121 : v262029 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ w067722 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (w149666 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (w149666 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ
                       (rename .inr (ξ z.1))

def w213036 : v963597 (Fin 𝓛.s) (v301926 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => w215121 𝓛 a ξ (v842903 𝓛 a ξ j)

def w540482 : v262029 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def v779970 : w067722 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => w540482 𝓛 a ξ (v842903 𝓛 a ξ j)

def w343261 (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : v262029 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def v466447 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (w067722 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => w343261 𝓛 a ξ v i (v842903 𝓛 a ξ j)

theorem w640191 (δ : v262029 𝓛 a ξ) : aeval (v779970 𝓛 a ξ) (w149666 𝓛 a ξ δ) =
    w540482 𝓛 a ξ δ := by
  simp [w149666, v779970]

theorem w240595 (l : Fin d) : aeval (v779970 𝓛 a ξ) (v724479 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [v724479, h, ↓reduceDIte]
    simp [v779970, w696161 h]
  · rw [w455121 𝓛 a ξ ⟨l, h⟩, map_sub, w640191]
    simp [w540482]

theorem w607146 (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (v779970 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (v724479 𝓛 a ξ l)) m :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact w240595 𝓛 a ξ l

theorem w208855 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    w021680 c (v779970 𝓛 a ξ) (lift 𝓛 a ξ P) = w021680 c a P := by
  rw [w276559, w276559, lift, w922060, w607146]

variable {𝓛 a}

theorem w793412 (c : 𝓛.γ → k) (hS : w960950 𝓛 c a) (δ : v262029 𝓛 a ξ) :
    w021680 c (v779970 𝓛 a ξ) (w215121 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [w215121, w208855, ← w164211]
    exact hS.1 u.1 u.2
  · simp [w215121, w276559, aeval_rename, w640191, w540482]
  · rw [w215121, map_sub, w208855, w276559, w276559, aeval_rename, aeval_rename]
    simp [Function.comp_def, w640191, w540482]

theorem w971493 (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : w067722 𝓛 a ξ) : v779970 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [v779970, Sum.elim_inr]
    rcases v842903 𝓛 a ξ j with u | _ | z
    · exact w848253 a u.1
    · exact one_ne_zero
    · exact z.2

end w439130.v274497.w724930

end
