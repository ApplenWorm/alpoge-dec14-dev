module
public import P.M67789
public import P.M51870
public import P.M21397
public import P.M48354

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

abbrev w256659 (g : ℕ) : ℕ := 8 * (8 * g - 8) ^ 4

abbrev w566519 (g d : ℕ) : Type := Fin 3 → Fin (w738265 g d) → Fin (w256659 g + 1)

def w194980.w985465 {g d : ℕ} (X : w194980 g d) (e : Fin (w738265 g d) → X.K) {l : HeightOneSpectrum (𝓞 X.F)}
    (r : w652785 X.K X.v911682 X.L l) (la la' : w566519 g d) : Prop :=
  ∃ (e' : Fin (w738265 g d) → r.w525114) (G G' : r.w116844[X][Y]),
    (∀ a, e' a = r.reduction.v711957 (algebraMap X.K X.L (e a / w093574 X.F X.x r.coord ^ 4))) ∧
    w788771 (((4 : ℕ) : ℤ) • w963748 r.w116844 (r.reduction.v711957 (algebraMap X.K X.L r.coord)))
      (w816767 e' la) G ∧
    w788771 (((4 : ℕ) : ℤ) • w963748 r.w116844 (r.reduction.v711957 (algebraMap X.K X.L r.coord)))
      (w816767 e' la') G' ∧
    ∀ P : v921748 r.w116844 r.w525114,
      (P.1 (w125730 (w816767 e' la)) ≤ 1 ∧ P.1 (aeval (w125730 (w816767 e' la)) (w650994 (8 * g - 8) G)) = 1) ∨
        w966096 (w125730 (w816767 e' la')) (w949413 (w816767 e' la')) G' P

variable {s : w119141} {d : ℕ}

structure w433795 (la : s.σ.Γ → w566519 s.σ.g d) (X : w194980 s.σ.g d) (e : Fin (w738265 s.σ.g d) → X.K) where
  G : s.σ.Γ → X.F[X][Y]
  π : X.F[X]
  a : Fin s.β.r → X.F
  pair : HeightOneSpectrum (𝓞 X.F) → s.σ.Γ × s.σ.Γ
  w400542 : ∀ c, X.w889952 e (la c) (G c)
  covers : X.v665085 e (la (s.σ.base 0)) (la (s.σ.base 1)) (G (s.σ.base 0)) (G (s.σ.base 1))
  simple : ∀ P : v921748 X.v911682 X.L,
    P.v121985 (algebraMap X.K X.L (w816767 e (la s.σ.w827718) 0)) + X.w692453 P ≤ 1
  monic : w829881 s.β.d π
  two_le : 2 ≤ s.β.r
  injective : Function.Injective a
  branch : ∀ t : X.L, t = algebraMap X.K X.L (aeval (w125730 (w816767 e (la s.σ.w827718))) π) →
    ∀ P : v921748 X.v911682 X.L, P.1 (algebraMap X.K X.L (w125730 (w816767 e (la s.σ.w827718)))) ≤ 1 →
      (∀ i, P.ev t ≠ algebraMap X.F X.v911682 (a i)) → P.v121985 (t - algebraMap X.v911682 X.L (P.ev t)) = 1
  w253013 : ∀ l (hl : l ∉ X.S), X.w985465 e (X.place l hl) (la (pair l).1) (la (pair l).2)

private theorem w194980.w604028 {g d : ℕ} (X : w194980 g d) {T : X.K} (hT : Transcendental X.F T) :
    w093574 X.F T X.x * w093574 X.F X.x T = 1 := by
  apply (algebraMap X.K X.L).injective
  have hTs := w798476 X.v911682 X.L hT
  have h := w534764 hTs (w798476 X.v911682 X.L X.transcendental) (algebraMap X.K X.L T)
  rw [w853243 hTs] at h
  rw [map_mul, map_one, w567621 X.v911682 X.L hT, w567621 X.v911682 X.L X.transcendental]
  exact h.symm

private theorem w600239 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (r : w483981 ι → F)
    (v : v189202 ι) : w473284 r v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  unfold v370472.w379305
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    have h0 := congrArg (fun p => coeff p 0) h
    simp at h0

def w119141.w682452 (s : w119141) : ℕ := s.σ.w095456 ^ 2 + s.β.r

def w119141.w387067 (s : w119141) : ℕ :=
  Fintype.card (w852238 s.σ.g) * s.w252263 * ((8 * s.σ.w095456 + 2) * s.w682452)

namespace w433795

variable {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d} {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e)

abbrev w940468 (_C : w433795 la X e) (c : s.σ.Γ) : X.K := w125730 (w816767 e (la c))

abbrev w225255 (_C : w433795 la X e) (c : s.σ.Γ) : X.K := w949413 (w816767 e (la c))

abbrev v969489 (c : s.σ.Γ) : X.K := aevalAeval (C.w940468 c) (C.w225255 c) (derivative (C.G c))

def w384502 : s.w114624 → X.K
  | .inl c => C.w940468 c
  | .inr v => (aeval (C.w940468 s.σ.w827718) C.π - algebraMap X.F X.K (C.a v.1.2.1)) /
      algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1)

def w906116 : s.w114624 → X.K
  | .inl c => C.v969489 c ^ s.σ.w095456
  | .inr v => aeval (C.w384502 (.inr v)) (w473284 (v370472.w252216 C.a) v)

private theorem w520326 : 0 < s.σ.w095456 := by
  have := s.σ.two_le
  unfold v088177.w095456
  omega

private theorem w526110 (c : s.σ.Γ) : w829881 s.σ.w095456 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.w095456 := (C.w400542 c).v416253 s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.w400542 c).w342427.monic.coeff_natDegree

private theorem w456660 (v : v189202 (Fin s.β.r)) :
    algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1) ≠ 0 :=
  (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne v.2.1.symm))

private theorem w955651 (v : v189202 (Fin s.β.r)) : aeval (C.w940468 s.σ.w827718) C.π =
    aeval (C.w384502 (.inr v)) (Polynomial.C (C.a v.1.2.2 - C.a v.1.2.1) * Polynomial.X + Polynomial.C (C.a v.1.2.1)) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  simp only [w384502]
  rw [mul_div_cancel₀ _ (C.w456660 v), sub_add_cancel]

private theorem w063235 (v : v189202 (Fin s.β.r)) :
    X.F⟮C.w384502 (.inr v)⟯ = X.F⟮aeval (C.w940468 s.σ.w827718) C.π⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · simp only [w384502]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [C.w955651 v, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)

theorem w468393 (η : s.w114624) : Transcendental X.F (C.w384502 η) := by
  cases η with
  | inl c => exact (C.w400542 c).w342427.transcendental
  | inr v =>
    have H := (C.w400542 s.σ.w827718).w342427.w795593 s.β.d_pos C.monic
    rw [C.w955651 v] at H
    exact (transcendental_aeval_iff.1 H).1

theorem w821959 (η : s.w114624) : finrank X.F⟮C.w384502 η⟯ X.K = s.σ.w095456 * s.w044206 η := by
  cases η with
  | inl c =>
    change finrank X.F⟮C.w940468 c⟯ X.K = s.σ.w095456 * 1
    rw [mul_one, ← (C.w400542 c).w342427.natDegree_eq]
    exact (C.w400542 c).v416253 s.σ.two_le
  | inr v =>
    change finrank X.F⟮C.w384502 (.inr v)⟯ X.K = s.σ.w095456 * s.β.d
    rw [C.w063235 v]
    exact (C.w400542 s.σ.w827718).w342427.w361461 (C.w526110 _) w520326 s.β.d_pos C.monic

theorem w725497 (η : s.w114624) : FiniteDimensional X.F⟮C.w384502 η⟯ X.K := by
  have hd : 0 < s.w044206 η := by cases η <;> simp [w119141.w044206, s.β.d_pos]
  exact Module.finite_of_finrank_pos (by rw [C.w821959]; exact Nat.mul_pos w520326 hd)

theorem w988359 (η : s.w114624) : C.w906116 η ≠ 0 := by
  cases η with
  | inl c => exact pow_ne_zero _ (C.w400542 c).v915263.2.1
  | inr v => exact fun h => C.w468393 (.inr v) ⟨_, w600239 _ v, h⟩

theorem w933641 (η : s.w114624) :
    w093574 X.F (C.w384502 η) X.x ≠ 0 ∧ w093574 X.F (C.w384502 η) X.x * w093574 X.F X.x (C.w384502 η) = 1 := by
  have h := X.w604028 (C.w468393 η)
  exact ⟨left_ne_zero_of_mul_eq_one h, h⟩

def v761929 (η : s.w114624) : Frame X.F X.K where
  T := C.w384502 η
  μ := C.w906116 η * w093574 X.F (C.w384502 η) X.x
  transcendental := C.w468393 η
  finite := C.w725497 η
  w559037 := mul_ne_zero (C.w988359 η) (C.w933641 η).1

def w129725 (l : HeightOneSpectrum (𝓞 X.F)) : Set (w483981 (Fin s.β.r)) :=
  v370472.w331140 (FinitePlace.mk l).1 C.a 1

def w110820 (v : InfinitePlace X.F) : Set (w483981 (Fin s.β.r)) :=
  v370472.w331140 v.1 C.a (Fintype.card (Fin s.β.r) + 1)

def w467293 (Q : Set (w483981 (Fin s.β.r))) : Set s.w114624 := Sum.inr '' {v | w324842 Q v}

theorem w662488 (hT : w177396) (l : HeightOneSpectrum (𝓞 X.F)) (i : Fin s.β.r) :
    v370472.w733139 (C.w129725 l) Finset.univ i := by
  have hna : IsNonarchimedean (FinitePlace.mk l).1 := fun x y => by
    simpa [FinitePlace.coe_apply] using (FinitePlace.mk l).add_le x y
  exact hT.w394362 (Fin s.β.r) X.F _ C.a C.injective hna i

theorem w312319 (hT : w177396) (v : InfinitePlace X.F) (i : Fin s.β.r) :
    v370472.w733139 (C.w110820 v) Finset.univ i :=
  hT.w862706 (Fin s.β.r) X.F v.1 C.a C.injective i

open Classical in
def w215121 (hT : w177396) : w979426 X.F X.K s.w114624 where
  frame := C.v761929
  w931462 l := if l ∈ X.S then w467293 (C.w129725 l) else {.inl (C.pair l).1}
  w404215 v := w467293 (C.w110820 v)
  w749894 l := by
    split_ifs
    · obtain ⟨v, w573381⟩ := w031211 (C.w662488 hT l ⟨0, by have := C.two_le; omega⟩)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
      exact ⟨_, v, w573381, rfl⟩
    · exact Set.singleton_nonempty _
  w838483 v := by
    obtain ⟨w, hw⟩ := w031211 (C.w312319 hT v ⟨0, by have := C.two_le; omega⟩)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
    exact ⟨_, w, hw, rfl⟩

def w116414 (f : w962455 s.σ.g → X.K) (η : s.w114624) : w852238 s.σ.g → X.K
  | .inl i => (C.v761929 η).triv i.1.1 (f i)
  | .inr true => C.w906116 η
  | .inr false => C.w225255 (s.w702092 η)

structure w200862 (f : w962455 s.σ.g → X.K) (b : w201712 s X.F) : Prop where
  w380616 : b.w776169
  w399135 : ∀ c, b.w399135 c = C.G c
  poly : w609803.w270279 b.branch = C.π
  value : b.v080867 = C.a
  w136368 : ∀ c i, aevalAeval (C.w940468 c) (C.w225255 c) (b.w136368 c (s.basis i)) * w093574 X.F X.x (C.w940468 c) ^ i.1.1 =
    f i * C.v969489 c ^ (i.1.1 * s.σ.w095456)
  w667821 : ∃ t : X.F, t ≠ 0 ∧ ∀ c c' j,
    aevalAeval (C.w940468 c) (C.w225255 c) (b.w136368 c (s.σ.s c' j)) * w093574 X.F X.x (C.w940468 c) ^ 4 =
      t • w816767 e (la c') j * C.v969489 c ^ (4 * s.σ.w095456)

end w433795

end w439130.w250134
