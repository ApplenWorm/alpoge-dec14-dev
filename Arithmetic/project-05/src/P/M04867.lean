import Mathlib.Data.Rat.Star
import P.M84228
import P.M44166
import P.M22665
import P.M65588
import P.M41187

section

section
open w403962.v227629
namespace w403962.w732699

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w982096} [NumberField M] {E : ℚ →
    w456366} {θ : w882018 n → w456366}
  {Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)} {e : w456366 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w882018 n)} {R : Finset (w882018 n)} {F : w340506 n → ℂ}

theorem w196929 (t : ℚ) : w244397 (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [w244397, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def w647451 (n : Type) [Fintype n] : w882018 n →ₗ[ℚ] w882018 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ w126535 (fun _ _ _ => by simp [w126535]; ring) (fun _ _ _ => by
    simp [w126535]; ring)
    (fun _ _ _ => by simp [w126535]; ring) (fun _ _ _ => by simp [w126535]; ring)

omit [DecidableEq n] in
theorem w435406 (a b : w882018 n) : w126535 a b = w647451 n a b := rfl

theorem w249960 {a : w882018 n} (h : ∀ b ∈ w429632 n,
    ∃ z : ℤ, w126535 a b = z) : a ∈ w429632 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine w204794.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [w126535] using h (0, Pi.single i 1) (w204794.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (w204794.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [w126535, neg_eq_iff_eq_neg] using hz⟩

end w403962.w732699

end

section
open w403962.w393261 w403962.v227629
namespace w403962.w732699

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w982096} [NumberField M] {E : ℚ →
    w456366} {θ : w882018 n → w456366}
  {Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)} {e : w456366 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w882018 n)} {R : Finset (w882018 n)} {F : w340506 n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure w471588 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  w916375 : ∀ i j, β (u i) (u j) = 0
  w340883 : ∀ i j, β (v i) (v j) = 0
  w606797 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem w471588.v548843 (w815951 : ∀ x y,
    β x y = -β y x) (G : w471588 β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.w340883, G.w606797] using congrArg (fun x => β x (v i)) ha
  · simpa [G.w916375, G.w606797] using congrArg (β (u i)) ha

theorem w471588.w542279 (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : w471588 β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : w142481 β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, w471588 β Λ u' v' := by
  have w654060 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.w606797]; split_ifs <;> simp
  have w775305 : ∀ w j, β (w142481 β u v w) (u j) = 0 ∧
    β (w142481 β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [w142481, LinearMap.sum_apply, G.w916375, G.w340883, G.w606797, w654060]
  have w942729 : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, w142481 β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => w942729 hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => w942729 hw (G.mem i).1 (G.mem i).2))
  have hx := w775305 w
  have hx' := mem w hΛ
  generalize w142481 β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, w223984, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := w775305 y
  have a : β x (w142481 β u v y) = d := by simp [w142481, hx, y2]
  have hy' := mem y w223984
  generalize w142481 β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have w169351 : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, w169351 hx, G.w916375]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, w169351 hy, G.w340883]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, w169351 hy, G.w606797]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem w205309 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      w471588 β Λ u v ∧ ∀ w ∈ Λ, w142481 β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      w471588 β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.w542279 alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.v548843 alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def w419488 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (w882018 n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def w720547 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (w882018 n) :=
  LinearMap.mk₂ ℚ w126535 (fun _ _ _ => by simp [w126535]; ring) (fun _ _ _ => by
    simp [w126535]; ring)
    (fun _ _ _ => by simp [w126535]; ring) fun _ _ _ => by simp [w126535]; ring

omit [DecidableEq n] in
theorem w703020 (a : w882018 n) :
    ∀ i, (w419488 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [w419488]

theorem w955447 (a : w882018 n) (i : n) :
    w126535 a (w419488 n (.inr i)) = a.1 i ∧
      w126535 a (w419488 n (.inl i)) = -a.2 i := by
  simp [w419488, w126535, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem w468252 (a b : w882018 n) :
    w720547 n a b = -w720547 n b a := by
  simp [w720547, w126535, dotProduct_comm]

omit [DecidableEq n] in
theorem w108848 {a : w882018 n} :
    a ∈ w429632 n ↔ ∀ i, ∃ z : ℤ, (w419488 n).repr a i = z := by
  simp [w429632, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    w703020,
    eq_comm]

theorem w416625 (i) : w419488 n i ∈ w429632 n :=
    w108848.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem w512212 {a b : w882018 n}
    (ha : a ∈ w429632 n) (hb : b ∈ w429632 n) : ∃ z : ℤ, w126535 a b = z := by
  choose x hx using w108848.1 ha
  choose y hy using w108848.1 hb
  simp only [w703020] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [w126535, dotProduct, ← hx, ← hy]

theorem w685218 {ι : Type} (v : Module.Basis ι ℚ (w882018 n))
    {a : w882018 n} (h : ∀ i, w126535 (v i) a = 0) :
    a = 0 := by
  have : (w720547 n).flip a = 0 := v.ext h
  have k := fun i => (w468252 a (w419488 n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (w955447 a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((w955447 a i).2.symm.trans ((k _).trans neg_zero)))

end w403962.w732699

end

section
open w403962.v227629
namespace w403962.w732699

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : w982096} [NumberField M]
  {E : ℚ → w456366} {θ : w882018 n → w456366} {Φ : w558530 M →* AddMonoid.End
    (w882018 n ⧸ w429632 n)} {θ' : w882018 n' → w456366}
  {Φ' : w558530 M →* AddMonoid.End (w882018 n' ⧸ w429632 n')} {e : w456366 →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem w872807 (a b : w882018 n) :
    w126535 a b = -w126535 b a := by simp [w126535, dotProduct_comm]

theorem w269633 {l : ℕ} (w702372 : l ≠ 0) {Q : AddSubgroup (w882018 n)}
    (h : w429632 n ≤ Q) {x : w882018 n}
    (hx : l • x ∈ w429632 n) (k : ∀ b ∈ w429632 n,
      (∀ y ∈ Q, l • y ∈ w429632 n → ∃ z : ℤ, w126535 b y = z) →
      ∃ z : ℤ, w126535 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : w882018 n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w702372
  have key : ∀ y : w882018 n, l • y ∈ w429632 n →
    (f y = 0 ↔ ∃ z : ℤ, w126535 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := w204794.1 hy
    choose u hu using h1
    choose v w573381 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace w573381 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (w573381 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : w882018 n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : w882018 n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← w573381] <;>
        field_simp
    have e' : w126535 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [w126535, dotProduct, ← hu, ← w573381, mul_assoc, mul_left_comm]
    have : f y = (w126535 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ w429632 n → ∃ z : ℤ, w126535 (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [w872807, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (w249960 fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end w403962.w732699

end

end

section

section
open w403962.v227629 w403962.w738372
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace w403962.w732699

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w982096} [NumberField M] {e : w481216 →+* ℂ} {ε : ℚ →
    w481216}

structure w366926 (M : w982096) (e : w481216 →+* ℂ) (ε : ℚ →
    w481216) (n : Type) [Fintype n] [DecidableEq n] where
  θ : w882018 n → w481216
  Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)
  Ω : Matrix n n ℂ
  c : ℂ
  w691979 : w822855 ε θ Φ
  w457948 : w246677 e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem w691579 (t : ℚ) (a : w882018 n) :
    w940000 (t • a) = (t : ℝ) • w940000 a := by ext <;> simp [w940000]

structure w101292 (Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n))
    (l : ℕ) (L : AddSubgroup (w882018 n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, w126535 a b = z
  le : ∀ a ∈ L, l • a ∈ w429632 n
  w006465 : ∀ g (a a' : w882018 n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end w403962.w732699

end

end

section
open w403962.v227629
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408

theorem w587706 (e : w456366 →+* ℂ) :
    ∃ E : ℚ → w456366, ∀ t, e (E t) = w244397 t := by
  choose E hE using fun t : ℚ => w673185 e (w490886 t)
  exact ⟨E, hE⟩

end w403962.w732699.w418408

end

end

section
open w403962.v227629
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace w403962.w732699

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w982096} [NumberField M] {e : w456366 →+* ℂ} {ε : ℚ →
    w456366}

theorem w684469 : w876888 Ω Ω (LinearMap.id : w882018 n →ₗ[ℚ] w882018 n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem w796658 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : w882018 n →ₗ[ℚ] w882018 n'}
    {ψ : w882018 n' →ₗ[ℚ] w882018 m} (k : w876888 Ω Ω' φ)
      (k' : w876888 Ω' W ψ) : w876888 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def w429469 (i : ι) : w882018 (m i) →ₗ[ℚ] w882018 (Σ i, m i) where
  toFun a := w486571 (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem w024948 (i j : ι) (a : w882018 (m j)) :
    w129427 i (w429469 j a) = Pi.single (M := fun i => w882018 (m i)) j a i :=
  rfl

theorem w587105 (i : ι) :
    w876888 (blockDiagonal' W) (W i) (w129427 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (w635570 (w940000 a) i).symm⟩

theorem w184037 (i : ι) :
    w876888 (W i) (blockDiagonal' W) (w429469 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (w635570 (Ω := W) (w940000 (w429469 i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => w424233 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem w381024 (y : ∀ i, w882018 (m i) →ₗ[ℚ] w882018 (m i)) (i a) :
    w129427 i (w291295 y a) = y i (w129427 i a) := rfl

end

end w403962.w732699

end

end

section
open w403962.v227629 w403962.w738372
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace w403962.w732699

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w982096} [NumberField M] {e : w481216 →+* ℂ} {ε : ℚ →
    w481216}

theorem w101292.v891801 {Φ : w558530 M →* AddMonoid.End
    (w882018 n ⧸ w429632 n)} {l : ℕ} {L : AddSubgroup (w882018 n)}
    (h : w101292 Φ l L) {a : w882018 n} (ha : a ∈ w429632 n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := w512212 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change w720547 n _ _ = w720547 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem w101292.w330043 {Φ : w558530 M →* AddMonoid.End
    (w882018 n ⧸ w429632 n)} {l : ℕ} {L : AddSubgroup (w882018 n)}
    (h : w101292 Φ l L) : ∃ T : w882018 n ≃ₗ[ℚ] w882018 n,
      (∀ a b, w126535 (T a) (T b) = w126535 a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ w429632 n := by
  have hl := h.ne
  have w702372 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ w429632 n, l • a ∈ L := fun _ => h.v891801
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    w205309 (β := w720547 n) (Λ := L) w468252
    (fun x hx =>
    w685218 (w419488 n) fun i => by
      have := hx _ (m _ (w416625 i))
      rw [map_nsmul, w468252] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (w419488 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ w702372, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (w416625 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.v548843 w468252) sp
  have c := Fintype.card_congr ((w419488 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (w419488 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (w419488 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (w419488 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (w720547 n).comp T T = w720547 n :=
    LinearMap.BilinForm.ext_basis (w419488 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.w916375]
      simp [w720547, w419488, w126535]
    · rw [t1, t2, G.w606797]
      simp [w720547, w419488, w126535, Pi.single_apply, eq_comm]
    · rw [t2, t1, w468252, G.w606797]
      simp [w720547, w419488, w126535, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.w340883]
      simp [w720547, w419488, w126535])
  replace k : ∀ a b, w126535 (T a) (T b) = w126535 a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => w108848.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [w703020, Sum.elim_inl, ← (w955447 a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (w955447 a i).2] at hz
      exact ⟨-z, by rw [w703020, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (w419488 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := w108848.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end w403962.w732699

end

end

section
open w403962.v227629
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev w534415 (L : w982096) (n : Type) :=
  w558530 L →* AddMonoid.End (w882018 n ⧸ w429632 n)

def w978993 {L : w982096} (E : ℚ → w456366) (θ : w882018 n →
    w456366) (Φ : w534415 L n) : Prop :=
  ∀ τ (a a' : w882018 n), Φ τ a = a' → ∃ c : w456366, c ≠ 0 ∧
    (fun b => τ.1 (w880829 4 E θ a b)) = c • w880829 4 E θ a'

end w403962.w732699.w418408

end

end

section
open w403962.w864268 w403962.v227629
open Matrix Module
noncomputable section
namespace w403962.w732699

variable {K M L : w982096} [NumberField K] [NumberField M] [NumberField L] {A : w667230 K}
    {e : w456366 →+* ℂ}
  {ε : ℚ → w456366} {g l : ℕ} {π : w882018 (Fin g) →+ w316265 A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)}

theorem w911634 {N g : ℕ} (w314287 : N ≠ 0) :
    {y : w882018 (Fin g) ⧸ w429632 (Fin g) | N • y = 0}.Finite ∧
    {y : w882018 (Fin g) ⧸ w429632 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : w882018 (Fin g) ⧸ w429632 (Fin g) | N • y = 0} ⊆
      Set.range fun b : v892385 (Fin g) N =>
        (w560311 b : w882018 (Fin g) ⧸ w429632 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := w559830 w314287 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end w403962.w732699

end

end

end
