import P.M85863

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w688618
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.L w581521.w438664.Q Filter Topology
open w933418 (w940399 v159054 v083616)
open Lie (v298013)
variable {D : w063846} {C : D.v410370} {s : w681938} {E : w196953 s D} {q c : w427199 s.s.N ℂ} {x y : w295602 D.n ℝ} {Z a z : w295602 s.s.N ℂ} {Λ : w476069.v574918 s.l}
  {U : w508236 D.n} {t : w295602 D.n ℤ} {N M : ℕ} {θ : w427199 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : w933418.w132440 C s.s K N} {ξ : g.R →+* ℂ}

theorem w648953 {n : ℕ} {A B : w427199 n ℚ} (h : B ∈ Algebra.adjoin ℚ {A}) {l r : ℚ} (k : ∀ a, A *ᵥ a = l • a → B *ᵥ a = r • a)
    (o : Fin n → ∃ a ≠ 0, A *ᵥ a = l • a) {F : Type} [Field F] [CharZero F] {m : ℕ} {E : Matrix (Fin m) (Fin n) F} {A' : w427199 m F}
    (c : ∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) {a} (e : A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a) : E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
  obtain ⟨r', h⟩ : ∃ r : ℚ, ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (E : Matrix (Fin m) (Fin n) F) (A' : w427199 m F),
      (∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) → ∀ a, A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a → E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
    clear k
    induction h using Algebra.adjoin_induction with
    | mem x e => exact ⟨l, fun F _ _ m E A' c a h => by rw [show x = A from e, c, h]⟩
    | algebraMap r => exact ⟨r, fun F _ _ m E A' c a h => by
        rw [← mulVec_smul, algebraMap_eq_diagonal, diagonal_map Rat.cast_zero]
        exact congrArg _ (funext fun i => mulVec_diagonal _ _ i)⟩
    | add x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r + r', fun F _ _ m E A' c a h => by
        rw [Matrix.map_add _ Rat.cast_add, add_mulVec, mulVec_add, u F m E A' c a h, v F m E A' c a h, Rat.cast_add, add_smul]⟩
    | mul x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r * r', fun F _ _ m E A' c a h => by
        have v := v F m E A' c a h
        rw [show (x * y).map Rat.cast = x.map Rat.cast * y.map Rat.cast from Matrix.map_mul (f := Rat.castHom F), ← mulVec_mulVec,
          u F m E A' c _ (by rw [v, mulVec_smul, h, smul_comm]), v, smul_smul, Rat.cast_mul]⟩
  obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · rw [← mulVec_smul]; exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨b, w277002, u⟩ := o i
  have := h ℚ n 1 A (fun a => by rw [one_mulVec, one_mulVec]; rfl) b (by rwa [one_mulVec])
  rw [one_mulVec, one_mulVec] at this
  exact smul_left_injective ℚ w277002 (this.symm.trans (k b u)) ▸ h F m E A' c a e
theorem v620471 (F : Type) [Field F] [CharZero F] (t : w295602 D.n ℤ) : (ad D.L ℚ (w684624 t)).map Rat.cast = ad D.L F fun i => t i := by
  ext; simp [ad, Matrix.sum_apply, w684624]
theorem v505063 (G : v893965 D U t y) : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 := by
  rw [w605519, neg_eq_zero, show w729349 (w684624 t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← v620471]
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ G.1.2.2
  rintro _ ⟨b, m, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec _ b i).symm.trans (by rw [G.2.2.1 b m]; simp)
theorem v745273 (p : v071449 s E 0 y) (h : q * E = c * E) : q = c := by
  obtain ⟨S, u⟩ := (w106151.1 p).2.1
  exact Matrix.ext_of_mulVec_single fun i => by rw [← u.w410163 (Pi.single i 1), mulVec_mulVec, h, ← mulVec_mulVec]
theorem w456816 (T : w385834 D t θ M) (p : v071449 s E 0 y) (h : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0) : v159054 θ y = y ∧ ∃ c, v298013 s.H.L c ∧ w925180 s.H s.μ c ∧
    E * v083616 θ = c * E ∧ ∀ z, ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ↔ (c - 1) *ᵥ z = 0 := by
  obtain ⟨w456038, w475049⟩ := T.2.2 1 one_pos
  rw [pow_one] at w456038 w475049
  have o : Fin D.n → ∃ a ≠ 0, ad D.L ℚ (w684624 t) *ᵥ a = 0 := fun i => (eq_or_ne (w684624 t) 0).elim
    (fun e => ⟨Pi.single i 1, by simp, by rw [e, w611040, zero_mulVec]⟩) fun e => ⟨_, e, w567354 _⟩
  have e1 := @w648953 _ _ _ T.2.1 0 1 (fun a => by simpa using (w475049 a).2) (by simpa using o)
  have e2 := @w648953 _ _ _ w456038 1 0 (fun a => by simpa using (w475049 a).1) (by simpa [w475049] using o)
  have f : v159054 θ y = y := by
    simpa [v159054] using e1 (E := 1) (a := y) (fun a => (one_mulVec _).trans (congrArg _ (one_mulVec a).symm)) (by
      rw [w605519, neg_eq_zero, show w729349 (w684624 t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← v620471] at h
      simpa using h)
  have f' : v159054 θ⁻¹ y = y := by rw [← f, ← w354353, w840396 T.1, w221738, f]
  obtain ⟨c, c1, c2, w915672⟩ := w443893 p (f' ▸ w930579 (E' := E * v083616 θ) p (w991288 T.1) (by
    rw [Matrix.mul_assoc, ← w581521.w380013.K.w728465, w518282 T.1, w581521.w380013.K.w501138, Matrix.mul_one]))
  obtain ⟨S, u⟩ := (w106151.1 p).2.1
  refine ⟨f, c, c1, c2, w915672, fun z => ?_⟩
  rw [← u.w410163 z, sub_mulVec, sub_eq_zero, one_mulVec]
  have w905775 : ∀ a, E *ᵥ v083616 θ *ᵥ a = c *ᵥ E *ᵥ a := fun a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) w915672).trans (mulVec_mulVec _ _ _).symm)
  exact ⟨fun b => (w905775 _).symm.trans ((e1 (fun a => v620471 ℂ t ▸ u.w986238 _ a) (b.trans (by simp))).trans (by simp)), fun b =>
    (u.w986238 _ _).symm.trans (v620471 ℂ t ▸ (e2 w905775 (b.trans (by simp))).trans (by simp))⟩
theorem w424625 (A : w242892 s U t y Λ (q * E)) (u : v298013 s.H.L q) : z ∈ E.mulVec '' w341874 D U t y ↔ q *ᵥ z ∈ w778375 s Λ := by
  rw [← A.2.2]
  exact exists_congr fun b => and_congr_right fun _ => by rw [← mulVec_mulVec, (mulVec_injective_of_isUnit u.1).eq_iff]
theorem w731518 (gt : w470008) (A : w242892 s U t y Λ (q * E)) (u : v298013 s.H.L q) : z ∈ E.mulVec '' w341874 D U t y ↔
    ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ∧ w599387 s Λ (q *ᵥ z) := by
  rw [w424625 A u, gt D s U t y Λ _ A, ← mulVec_mulVec, ← w954675.w059037 u.2, (mulVec_injective_of_isUnit u.1).eq_iff' (mulVec_zero q)]
theorem w009536 (h : g.w662836 ξ y E) : v071449 s E 0 y := ⟨(g.fr _ _ _ h).1, by rw [neg_zero, w720762, Matrix.one_mul]; exact (g.fr _ _ _ h).2.1⟩
theorem w462446 (C : D.v410370) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem w394260 (h : g.w662836 ξ y E) : C.θ 3 y g.i ≠ 0 ∧ ∀ j, ξ (g.f j) = C.θ 3 y j / C.θ 3 y g.i :=
  have k := g.fr _ _ _ h
  have n : C.θ 3 y g.i ≠ 0 := fun e => (w462446 C).model.ne y k.1 (funext fun j => by rw [← k.2.2.1 j, e, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n (k.2.2.1 j)⟩
theorem v599770 (h : v298013 s.H.L q) : w231902 s.H ⊤ q := ⟨h, fun _ _ _ => trivial⟩

end w581521.w438664.w688618
