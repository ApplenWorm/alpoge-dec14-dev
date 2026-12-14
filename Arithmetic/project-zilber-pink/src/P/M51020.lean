import P.M50079

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.v274497.w205963
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : v963597 (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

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

theorem w976230 (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e := Finset.mem_map_of_mem _ (Finset.mem_univ j)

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
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (w406231 h)) else w149666 𝓛 a ξ (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem w834806 (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : w406231 h = j :=
  𝓛.e.injective (w696161 h)

theorem w071937 (j : Fin 𝓛.s) : v724479 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [v724479, w976230, ↓reduceDIte, w834806]

theorem w455121 (u : w286111 𝓛) : v724479 𝓛 a ξ u.1 = w149666 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [v724479, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ w067722 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (v724479 𝓛 a ξ l)) P

def w215121 : v262029 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ w067722 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (w149666 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (w149666 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ (rename .inr (ξ z.1))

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

theorem w640191 (δ : v262029 𝓛 a ξ) : aeval (v779970 𝓛 a ξ) (w149666 𝓛 a ξ δ) = w540482 𝓛 a ξ δ := by
  simp [w149666, v779970]

theorem w240595 (l : Fin d) : aeval (v779970 𝓛 a ξ) (v724479 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [v724479, h, ↓reduceDIte]
    simp [v779970, w696161 h]
  · rw [w455121 𝓛 a ξ ⟨l, h⟩, map_sub, w640191]
    simp [w540482]

theorem w607146 (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (v779970 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (v724479 𝓛 a ξ l)) m : MvPolynomial _ ℤ)) =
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
