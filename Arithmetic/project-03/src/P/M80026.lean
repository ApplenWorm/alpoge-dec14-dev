import P.M50399
import P.M59915

namespace w892023

open w217432 w239205 w123946 w242173.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w870640} [NumberField M] {E : ℚ → w340002} {θ : w811617 n → w340002}
  {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w811617 n)} {R : Finset (w811617 n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure w082795 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  w916375 : ∀ i j, β (u i) (u j) = 0
  w340883 : ∀ i j, β (v i) (v j) = 0
  w606797 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem w082795.v777704 (alt : ∀ x y, β x y = -β y x) (G : w082795 β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.w340883, G.w606797] using congrArg (fun x => β x (v i)) ha
  · simpa [G.w916375, G.w606797] using congrArg (β (u i)) ha

theorem w082795.v791119 (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : w082795 β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.w781426 β u v w ≠ 0) : ∃ u' v' : Option κ → W, w082795 β Λ u' v' := by
  have w654060 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.w606797]; split_ifs <;> simp
  have w775305 : ∀ w j, β (T.w781426 β u v w) (u j) = 0 ∧ β (T.w781426 β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.w781426, LinearMap.sum_apply, G.w916375, G.w340883, G.w606797, w654060]
  have w942729 : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.w781426 β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => w942729 hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => w942729 hw (G.mem i).1 (G.mem i).2))
  have hx := w775305 w
  have hx' := mem w hΛ
  generalize T.w781426 β u v w = x at hw hx hx'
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
  have a : β x (T.w781426 β u v y) = d := by simp [T.w781426, hx, y2]
  have hy' := mem y w223984
  generalize T.w781426 β u v y = y at hy a hy'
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

theorem w089910 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      w082795 β Λ u v ∧ ∀ w ∈ Λ, T.w781426 β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      w082795 β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.v791119 alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.v777704 alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def w518462 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (w811617 n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def w869785 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (w811617 n) :=
  LinearMap.mk₂ ℚ w419095 (fun _ _ _ => by simp [w419095]; ring) (fun _ _ _ => by simp [w419095]; ring)
    (fun _ _ _ => by simp [w419095]; ring) fun _ _ _ => by simp [w419095]; ring

omit [DecidableEq n] in
theorem w260909 (a : w811617 n) : ∀ i, (w518462 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [w518462]

theorem w658549 (a : w811617 n) (i : n) :
    w419095 a (w518462 n (.inr i)) = a.1 i ∧ w419095 a (w518462 n (.inl i)) = -a.2 i := by
  simp [w518462, w419095, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem w990808 (a b : w811617 n) : w869785 n a b = -w869785 n b a := by
  simp [w869785, w419095, dotProduct_comm]

omit [DecidableEq n] in
theorem w904698 {a : w811617 n} : a ∈ w829584 n ↔ ∀ i, ∃ z : ℤ, (w518462 n).repr a i = z := by
  simp [w829584, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, w260909,
    eq_comm]

theorem w901565 (i) : w518462 n i ∈ w829584 n := w904698.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem w165144 {a b : w811617 n} (ha : a ∈ w829584 n) (hb : b ∈ w829584 n) : ∃ z : ℤ, w419095 a b = z := by
  choose x hx using w904698.1 ha
  choose y hy using w904698.1 hb
  simp only [w260909] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [w419095, dotProduct, ← hx, ← hy]

theorem w964231 {ι : Type} (v : Module.Basis ι ℚ (w811617 n)) {a : w811617 n} (h : ∀ i, w419095 (v i) a = 0) :
    a = 0 := by
  have : (w869785 n).flip a = 0 := v.ext h
  have k := fun i => (w990808 a (w518462 n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (w658549 a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((w658549 a i).2.symm.trans ((k _).trans neg_zero)))

end w892023
