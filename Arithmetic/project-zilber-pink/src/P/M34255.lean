module

public import P.M58118
import P.M05544
import P.M07535

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w266426
open Flat (w844658)

def v023688 (δ : ℝ) : v297605 := !₂[-δ, 0]

def w896757 (δ : ℝ) : Fin 2 → v297605 := ![v023688 δ, v023688 δ + !₂[0, 1]]

def w045661 : Fin 2 → v297605 := ![0, 0 + !₂[0, 1]]

private theorem w720516 : w045661 = ![0, !₂[0, 1]] := by
  simp [w045661]

private theorem w278357 (δ : ℝ) : w896757 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w896757, v023688]

private theorem w898764 {δ : ℝ} (hδ : 0 ≤ δ) : w844658 (Sum.elim w045661 (w896757 δ)) - w844658 w045661 = δ :=
    by
  have h : Set.range (Sum.elim w045661 (w896757 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0,
      1]] := by
    rw [Set.Sum.elim_range, w720516, w278357]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    ext p; simp only [Set.mem_union, Set.mem_singleton_iff]
    have : (0 : v297605) = !₂[0, 0] := by ext i; fin_cases i <;> simp
    rw [this]; tauto
  rw [w119177 _ _ h, w620537 (by linarith) (by linarith) zero_le_one, w720516, w646768,
    dist_comm, dist_zero_right, w826420.w845169]
  simp; ring

private theorem w398802 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → v297605) {u v : V} (hu
    : y u = 0)
    (w573381 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ w844658 (Sum.elim y (w896757 δ)) - w844658 y := by
  have : Nonempty V := ⟨u⟩
  have hb : ∀ {W : Type} [Fintype W] (f : W → v297605), Bornology.IsBounded (Set.range f) :=
    fun f => (Set.finite_range f).isBounded
  refine (w898764 hδ).symm.trans_le ?_
  rw [w661398, w661398, w661398, w661398]
  refine w826420.w078337 (hb _) (hb _) (hb _) (hb _) fun θ => ?_
  have hyL : ∀ w, w295566 θ (y w) ≤ v928440 (Set.range (Sum.elim y (w896757 δ))) θ :=
    fun w => w826420.w859311 (Sum.elim y (w896757 δ)) (Sum.inl w) θ
  rcases le_total 0 (Real.cos θ) with hc | hc
  ·
    have h1 : v928440 (Set.range (Sum.elim w045661 (w896757 δ))) θ ≤ v928440 (Set.range w045661) θ := by
      refine w826420.w275308 fun w => ?_
      rcases w with i | i
      · exact w826420.w859311 _ i θ
      · refine le_trans ?_ (w826420.w859311 _ i θ)
        rw [w720516, w278357]
        fin_cases i <;> simp [w295566] <;> nlinarith [mul_nonneg hδ hc]
    linarith [w826420.w275308 hyL]
  ·
    have h1 : v928440 (Set.range (Sum.elim w045661 (w896757 δ))) θ ≤
        v928440 (Set.range (Sum.elim y (w896757 δ))) θ := by
      refine w826420.w275308 fun w => ?_
      rcases w with i | i
      · rw [w720516]
        fin_cases i
        · simpa [hu] using hyL u
        · simpa [w573381] using hyL v
      · exact w826420.w859311 (Sum.elim y (w896757 δ)) (Sum.inr i) θ
    have h2 : v928440 (Set.range y) θ ≤ v928440 (Set.range w045661) θ := by
      refine w826420.w275308 fun w => ?_
      rw [w720516, w826420.w592932]
      exact w826420.w220086 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1
        (hy w).2.2
    linarith

private theorem w331661 {δ : ℝ} (hδ : 0 ≤ δ) {t t' : v297605} (h : t' = v023688 δ + t) :
    w844658 (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') - w844658 (fun _ : Unit => t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') = Set.range ![t, t'] := by
    simp [Set.Sum.elim_range, Matrix.range_cons, Set.union_comm]
  rw [w119177 _ _ hr, w646768, w848425, h, add_comm, dist_self_add_right,
    w826420.w845169]
  simp [v023688, Real.sqrt_sq hδ]

private theorem w999747 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : v297605) ∈ segment ℝ (v023688 δ) !₂[x, 0] := by
  have hp : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i; fin_cases i
  · simp [v023688]; field_simp; ring
  · simp [v023688]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def w273546 (x : Fin q → ℝ) (r : Fin q) : v297605 := !₂[x r, 0]

abbrev w063538 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : v297605) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : w930260 :=
  w482381 1 (fun k => w444685 n p₀ (w273546 (z k)) (d k)) (fun i => w444685 n p₀ (w273546 (x i)) (c i)) m

abbrev w410389 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : v297605) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × w242071 n → ∀ v, (w063538 n m p₀ z d x c).X v :=
  w951546 1 m (fun k => w868569 p₀ (w273546 (z k)) (d k)) fun i => w868569 p₀ (w273546 (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem w934928 (p₀ : v297605) : w169289 (w063538 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (w410389 n m p₀
    z d x c) :=
  w013854 _ _ (fun _ => w222411 _ _ _) fun _ => w222411 _ _ _

theorem w543684 (p₀ : v297605) (σ) : (w063538 n m p₀ z d x c).v764731 (w410389 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (w242071 n)) := by
  rw [w989193, w013217, w013217]

private theorem w591145 {A : Type} {a : ι → v879065 A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω
    ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : w495694 a ψ (i, ω) l = w495694 a ψ (i', ω') l := by
  subst hi hω; rfl

private theorem w961636 (p₀ : v297605) :
    w925860 (w063538 n m p₀ z d x c) (w410389 n m p₀ z d x c) p₀ (fun σ => (σ.1.2, σ.2)) ∧
      w925860 (w063538 n m p₀ z d x c) (w410389 n m p₀ z d x c) (p₀ + !₂[0, 1]) fun σ => (σ.1.1, σ.2)
          := by
  exact ⟨w098924 (ψ := fun i => w868569 p₀ (w273546 (x i)) (c i)) (b := fun k => w444685 n p₀ (w273546 (z k))
      (d k))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩,
    w340100 (χ := fun k => w868569 p₀ (w273546 (z k)) (d k)) (a := fun i => w444685 n p₀ (w273546 (x i)) (c i))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩⟩

abbrev w958207 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : w930260 :=
  ext (w063538 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (w410389 n m 0 z d x c) Prod.snd (w896757 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (w242071 n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem w086848 {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (w063538 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (w242071 n)) / G) ≤
      (w958207 n m δ z d x c).ex F G := by
  have hV := w398802 hδ (w063538 n m 0 z d x c).y (u := Sum.inr none) (v := Sum.inl none) rfl rfl
      ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (w169289.w484402 (I := κ × ι) (M := w242071 n)
      (μ := fun p => m p.1 p.2) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (w934928 m z d x c 0) ?_ ?_
          (Sum.inr none)
      ((w961636 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2) (w896757 δ) hG)
    · gcongr
    · unfold w930260.ex; split_ifs <;> positivity
    · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) g s s' h <;>
        simp only [w410389, w951546, w495694, w868569] at h ⊢ <;> grind [Pi.smul_apply']
    · rintro ((_ | ⟨k, l⟩) | (_ | ⟨i, l⟩)) g s
      · rfl
      · by_cases hk : k = s.1.1 <;> simp [w410389, w951546, w495694, hk]
        rfl
      · rfl
      · by_cases hi : i = s.1.2 <;> simp [w410389, w951546, w495694, hi]
        rfl
  rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) <;> simp [w063538, w482381, v796793, v879065.w683382, w444685, w273546,
      w930260.up, hz, hx]

theorem w201083 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (w958207 n m δ z d x c).ex F G ≤
      (w063538 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (w242071 n)) / G) := by
  have h := (w934928 (n := n) m z d x c 0).w415904 F Prod.snd w045661 (fun u => ?_) (w896757 δ) hG
  · rwa [w898764 hδ] at h
  fin_cases u
  · exact (w961636 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2
  · exact (w961636 (n := n) m z d x c 0).2.mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev w778775 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : v879065 (w242071 n) :=
  (w444685 n (v023688 δ) (w273546 x) c).v760593 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev w554419 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : w242071 n → ∀ l, (w778775 n δ x c).X l
    :=
  w716667 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (w868569 (v023688 δ) (w273546 x) c)

theorem w386018 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (w778775 n δ x c).w151290 (w444685 n (v023688 δ) (w273546 x) c) := by
  obtain ⟨w644953⟩ := ‹Nonempty (w242071 n)›
  refine ⟨Fin q, inferInstance, fun r => Fin (n r), inferInstance, fun r ω => ω r, fun _ => 0,
    Relation.ReflTransGen.refl, fun r => ⟨{none, some r}, fun l => match l with
      | none => fun y => y r
      | some i => fun y => Function.update w644953 i y r, ?_, fun ω y hy l hl => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (w999747 (x := x r) hδ (hx r))
    exacts [⟨none, Or.inl rfl, rfl⟩, ⟨some r, Or.inr rfl, rfl⟩]
  · obtain rfl := (w222411 (v023688 δ) (w273546 x) c).eq hy
    obtain rfl | rfl := hl
    · rfl
    · simp [w868569]

theorem w987037 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (w958207 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (w063538 n m (v023688 δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let w590184 := fun k => w554419 n δ (z k) (d k - e)
  let w717434 := fun i => w554419 n δ (x i) (c i - e)
  have hcol : w925860 _ (w951546 1 m w590184 w717434) 0 fun σ => (σ.1.2, σ.2) := fun s s' h =>
    Prod.ext (w668983 (φ := w951546 1 m w590184 w717434) (Sum.inr none) s s' h) (funext fun r =>
      congrArg Prod.snd (w098924 (χ := w590184) (ψ := w717434) (w501155 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have w908846 : w925860 _ (w951546 1 m w590184 w717434) (0 + !₂[0, 1]) fun σ => (σ.1.1, σ.2) := fun s s' h =>
    Prod.ext (w668983 (φ := w951546 1 m w590184 w717434) (Sum.inl none) s s' h) (funext fun r =>
      congrArg Prod.snd (w340100 (χ := w590184) (ψ := w717434) (w501155 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have h1 := (w430269 (μ := fun σ => m σ.1.1 σ.1.2) (φ := w410389 n m 0 z d x c)
    Prod.snd (w896757 δ)).w222813 (w013854 1 m (χ := w590184) (ψ := w717434) (fun _ => (w222411 _ _
        _).v760593 _ _ _)
      fun _ => (w222411 _ _ _).v760593 _ _ _) ?_ (c := 2 * e) ?_ F hG
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact w437336 F hG (fun k => w386018 hδ (hz k) _) (fun i => w386018 hδ (hx
        i) _) m
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j)
    · exact w908846.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact w908846.mono fun _ _ h => w591145 (a := fun k => w444685 n 0 (w273546 (z k)) (d k))
        (fun k => w868569 0 (w273546 (z k)) (d k)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨k,
            none⟩)
    · exact (w668983 (φ := w951546 1 m w590184 w717434) (Sum.inl (some ⟨k, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · exact hcol.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hcol.mono fun _ _ h => w591145 (a := fun i => w444685 n 0 (w273546 (x i)) (c i))
        (fun i => w868569 0 (w273546 (x i)) (c i)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨i,
            none⟩)
    · exact (w668983 (φ := w951546 1 m w590184 w717434) (Sum.inr (some ⟨i, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · fin_cases j
      · exact (w098924 (χ := w590184) (ψ := w717434) (w501155 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
      · exact (w340100 (χ := w590184) (ψ := w717434) (w501155 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
  · intro s
    simp only [w590184, w717434, w033401, w989193, w921478, w013217]
    linarith

theorem w997214 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (w063538 n m (v023688 δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((w958207 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let μ : (κ × ι) × w242071 n → ℚ := fun σ => m σ.1.1 σ.1.2
  let φ₁ := w725329 (w063538 n m 0 z d x c) μ (w410389 n m 0 z d x c) Prod.snd (w896757 δ)
  let a₂ := ext (w958207 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => v023688 δ
  let φ₂ := w725329 (w958207 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => v023688 δ
  let φ₃ := w725329 a₂ μ φ₂ (fun σ => some σ.1.1) fun _ : Unit => v023688 δ + !₂[0, 1]
  have k₀ := w961636 (n := n) m z d x c 0
  have e₂ := (w430269 (μ := μ) (φ := w410389 n m 0 z d x c) Prod.snd
    (w896757 δ)).w415904 F (fun σ => some σ.1.2) (fun _ : Unit => 0)
      (fun _ => (k₀.1.ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1) (fun _ : Unit
          => v023688 δ) hG
  have e₃ := (w430269 (μ := μ) (φ := φ₁) (fun σ => some σ.1.2)
    fun _ : Unit => v023688 δ).w415904 F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
      (fun _ => ((k₀.2.ext _ _).ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1)
      (fun _ : Unit => v023688 δ + !₂[0, 1]) hG
  have w671926 : w925860 _ φ₃ (v023688 δ) Prod.snd := ((w496870 _ _ 0).ext _ _).ext _ _
  have hA1 : w925860 _ φ₃ (v023688 δ + !₂[0, 1]) Prod.snd :=
    ((w496870 _ _ 1).ext _ _).ext _ _
  have hB0 : w925860 _ φ₃ (v023688 δ) fun σ => some σ.1.2 := (w496870 _ _ ()).ext _ _
  have hB1 : w925860 _ φ₃ (v023688 δ + !₂[0, 1]) fun σ => some σ.1.1 := w496870 _ _ ()
  rw [w331661 hδ (add_zero _).symm] at e₂
  rw [w331661 hδ (congrArg (v023688 δ + ·) (zero_add _).symm)] at e₃
  have e₄ := (w934928 m z (fun k => d k - e) x (fun i => c i - e) (v023688 δ)).w222813
    (w430269 (a := a₂) (μ := μ) (φ := φ₂) (fun σ => some σ.1.1) fun _ : Unit => v023688 δ + !₂[0, 1])
        ?_ (c := -(2 * e)) ?_ F hG
  · exact e₄.trans (mul_le_mul_of_nonneg_left (e₃.trans (mul_le_mul_of_nonneg_right e₂
      (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩))
    · exact (((k₀.2.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => w591145 (a := fun k => w444685 n (v023688 δ) (w273546 (z k)) (d k - e))
        (fun k => w868569 (v023688 δ) (w273546 (z k)) (d k - e)) (Option.some.inj (hB1 s s' h)) (hA1 s s' h)
            (some ⟨k, none⟩)
    · exact ((((w668983 (φ := w410389 n m 0 z d x c) (Sum.inl (some ⟨k, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
    · exact (((k₀.1.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => w591145 (a := fun i => w444685 n (v023688 δ) (w273546 (x i)) (c i - e))
        (fun i => w868569 (v023688 δ) (w273546 (x i)) (c i - e)) (Option.some.inj (hB0 s s' h)) (w671926 s s' h)
            (some ⟨i, none⟩)
    · exact ((((w668983 (φ := w410389 n m 0 z d x c) (Sum.inr (some ⟨i, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
  · intro s
    simp only [a₂, φ₂, φ₁, μ, w958207, w033401, w543684]
    linarith

theorem w279606 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (w242071 n))
    let L := (w063538 n m (v023688 δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (w063538 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have hΛ : 2 * e = δ * Real.log (Fintype.card (w242071 n)) := by simp only [e]; ring
  have h1 := w086848 (n := n) F m z d x c hδ.le hz hx one_pos
  have h2 := w987037 (n := n) F m z d x c hδ hz hx e one_pos
  have h3 := w201083 (n := n) F m z d x c hδ.le one_pos
  have h4 := w997214 (n := n) F m z d x c hδ.le e one_pos
  simp only [div_one, hΛ] at h1 h2 h3 h4
  refine ⟨le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) (Real.exp_pos _), ?_⟩
  have hL : L ≤ H * (Real.exp (δ * Real.log (Fintype.card (Option ι))) *
      Real.exp (δ * Real.log (Fintype.card (Option κ)))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
    rfl
  rwa [mul_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]

end w357961.v174784.w266426
