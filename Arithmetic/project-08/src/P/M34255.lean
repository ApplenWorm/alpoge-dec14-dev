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

private theorem w720516 : w045661 = ![0, !₂[0, 1]] := by rw [w045661, zero_add]

private theorem w278357 (δ : ℝ) : w896757 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [w896757, v023688]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem w898764 {δ : ℝ} (hδ : 0 ≤ δ) : w844658 (Sum.elim w045661 (w896757 δ)) - w844658 w045661 = δ := by
  have h0 : (0 : v297605) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim w045661 (w896757 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, w720516, w278357, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [w119177 _ _ hr, w620537 (by linarith) (by linarith) zero_le_one, w720516, w646768,
    dist_zero_left, w826420.w845169]
  simp
  ring

private theorem w398802 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → v297605) {u v : V} (hu : y u = 0)
    (w573381 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ w844658 (Sum.elim y (w896757 δ)) - w844658 y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at w573381
  conv_lhs => rw [← w898764 hδ]
  simp only [w661398]
  refine w826420.w078337 (w826420.v192681 _) (w826420.v192681 _) (w826420.v192681 _)
    (w826420.v192681 _) fun θ => ?_
  have hmono : v928440 (Set.range y) θ ≤ v928440 (Set.range (Sum.elim y (w896757 δ))) θ :=
    w826420.w275308 fun w => w826420.w859311 (Sum.elim y (w896757 δ)) (.inl w) θ
  have w107963 : v928440 (Set.range w045661) θ = max (w295566 θ 0) (w295566 θ !₂[0, 1]) := by rw [w720516, w826420.w592932]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : v928440 (Set.range (Sum.elim w045661 (w896757 δ))) θ ≤ v928440 (Set.range w045661) θ := by
      refine w826420.w275308 ?_
      rintro (i | i)
      · exact w826420.w859311 w045661 i θ
      · rw [w107963, w278357]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact w826420.w220086 (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : v928440 (Set.range y) θ ≤ v928440 (Set.range w045661) θ := w107963 ▸ w826420.w275308 fun w =>
      w826420.w220086 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : v928440 (Set.range (Sum.elim w045661 (w896757 δ))) θ ≤ v928440 (Set.range (Sum.elim y (w896757 δ))) θ := by
      refine w826420.w275308 ?_
      rintro (i | i)
      · rw [w720516]
        fin_cases i
        exacts [hu ▸ w826420.w859311 (Sum.elim y (w896757 δ)) (.inl u) θ,
          w573381 ▸ w826420.w859311 (Sum.elim y (w896757 δ)) (.inl v) θ]
      · exact w826420.w859311 (Sum.elim y (w896757 δ)) (.inr i) θ
    linarith

private theorem w331661 {δ : ℝ} (hδ : 0 ≤ δ) (t : v297605) :
    w844658 (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => v023688 δ + t) - w844658 (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => v023688 δ + t) = Set.range ![0 + t, v023688 δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [w119177 _ _ hr, w646768, w848425, dist_add_right, dist_zero_left, w826420.w845169]
  simp [v023688, Real.sqrt_sq hδ]

private theorem w999747 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : v297605) ∈ segment ℝ (v023688 δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [v023688]; ring
  · simp [v023688]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def w273546 (x : Fin q → ℝ) (r : Fin q) : v297605 := !₂[x r, 0]

abbrev w063538 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : v297605) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : w930260 :=
  w482381 1 (fun k => w444685 n p₀ (w273546 (z k)) (d k)) (fun i => w444685 n p₀ (w273546 (x i)) (c i)) m

abbrev w410389 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : v297605) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × w242071 n → ∀ v, (w063538 n m p₀ z d x c).X v :=
  w951546 1 m (fun k => w868569 p₀ (w273546 (z k)) (d k)) fun i => w868569 p₀ (w273546 (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem w934928 (p₀ : v297605) : w169289 (w063538 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (w410389 n m p₀ z d x c) :=
  w013854 1 m (fun _ => w222411 _ _ _) fun _ => w222411 _ _ _

theorem w543684 (p₀ : v297605) (σ) : (w063538 n m p₀ z d x c).v764731 (w410389 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (w242071 n)) := by
  rw [w989193, w013217, w013217]

private theorem w591145 {A : Type} {a : ι → v879065 A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : w495694 a ψ (i, ω) l = w495694 a ψ (i', ω') l := by rw [hi, hω]

abbrev w958207 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : w930260 :=
  ext (w063538 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (w410389 n m 0 z d x c) Prod.snd (w896757 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (w242071 n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem w086848 {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (w063538 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (w242071 n)) / G) ≤
      (w958207 n m δ z d x c).ex F G := by
  have hC := w169289.w484402 F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (w934928 (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((w098924 1 m (w501155 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (w896757 δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (w930260.w068577 F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine w398802 hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : v297605, 0 ≤ p 0 → p 1 = 0 → let p' : v297605 := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : v297605, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → v297605) (c : ℝ) l (ω ω' : w242071 n),
        w868569 0 p c ω l = w868569 0 p c ω' l → w868569 0 p c (g • ω) l = w868569 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : w242071 n → w242071 n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact w815198 (ψ := fun k ω => w868569 (n := n) 0 (w273546 (z k)) (d k) (g • ω))
        (ψ' := fun k => w868569 (n := n) 0 (w273546 (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact w815198 (ψ := fun i ω => w868569 (n := n) 0 (w273546 (x i)) (c i) (g • ω))
        (ψ' := fun i => w868569 (n := n) 0 (w273546 (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have w579418 : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, w579418 _ _, rfl, w579418 _ _]

theorem w201083 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (w958207 n m δ z d x c).ex F G ≤
      (w063538 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (w242071 n)) / G) := by
  have h := (w934928 (n := n) m z d x c 0).w415904 F Prod.snd w045661 ?_ (w896757 δ) hG
  · rwa [w898764 hδ] at h
  · intro u
    fin_cases u
    · exact (w098924 1 m (w501155 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (w340100 1 m (w501155 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev w778775 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : v879065 (w242071 n) :=
  (w444685 n (v023688 δ) (w273546 x) c).v760593 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev w554419 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : w242071 n → ∀ l, (w778775 n δ x c).X l :=
  w716667 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (w868569 (v023688 δ) (w273546 x) c)

theorem w386018 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (w778775 n δ x c).w151290 (w444685 n (v023688 δ) (w273546 x) c) := by
  obtain ⟨w644953⟩ := ‹Nonempty (w242071 n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, v879065.w671985.v419109 _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update w644953 r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (w999747 hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (w222411 _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ w644953]

theorem w987037 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (w958207 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (w063538 n m (v023688 δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => w554419 n δ (z k) (d k - e)
  let ψ := fun i => w554419 n δ (x i) (c i - e)
  let χ₀ := fun k => w868569 (n := n) 0 (w273546 (z k)) (d k)
  let w652736 := fun i => w868569 (n := n) 0 (w273546 (x i)) (c i)
  have hM := w013854 1 m (χ := χ) (ψ := ψ) (fun _ => (w222411 _ _ _).v760593 _ _ _)
    fun _ => (w222411 _ _ _).v760593 _ _ _
  refine ((w430269 _ _).w222813 hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (w437336 F hG (fun k => w386018 hδ (hz k) _) (fun i => w386018 hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (w083281 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact w591145 χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => w815198 (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (w083281 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact w591145 w652736 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => w815198 (ψ := w652736) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (w083281 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (w083281 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [w033401, w543684, w989193, w921478, w921478, w013217, w013217]
    linarith

theorem w997214 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (w063538 n m (v023688 δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((w958207 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => w868569 (n := n) 0 (w273546 (z k)) (d k)
  let w652736 := fun i => w868569 (n := n) 0 (w273546 (x i)) (c i)
  let χ := fun k => w868569 (n := n) (v023688 δ) (w273546 (z k)) (d k - e)
  let ψ := fun i => w868569 (n := n) (v023688 δ) (w273546 (x i)) (c i - e)
  have h₁ := w430269 (μ := fun σ => m σ.1.1 σ.1.2) (φ := w410389 n m 0 z d x c) Prod.snd (w896757 δ)
  have h₂ := w430269 (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := w725329 _ (fun σ => m σ.1.1 σ.1.2) (w410389 n m 0 z d x c) Prod.snd (w896757 δ))
    (fun σ => some σ.1.2) fun _ : Unit => v023688 δ + 0
  have t₂ := h₁.w415904 F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => v023688 δ + 0) hG
  have t₃ := h₂.w415904 F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => v023688 δ + !₂[0, 1]) hG
  rw [w331661 hδ] at t₂ t₃
  refine ((w934928 m z _ x _ _).w222813 (w430269 _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact w591145 χ hk hω (some ⟨k, none⟩)
    · exact w815198 (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact w591145 ψ hi hω (some ⟨i, none⟩)
    · exact w815198 (ψ := ψ) (ψ' := w652736) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [w033401, w033401, w033401, w543684, w543684]
    linarith

theorem w279606 [Nonempty (w242071 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (w242071 n))
    let L := (w063538 n m (v023688 δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (w063538 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (w242071 n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (w086848 F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (w987037 F m z d x c hδ hz hx e one_pos)
  have h2 := w997214 F (n := n) m z d x c hδ.le e one_pos
  have h3 := w201083 F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end w357961.v174784.w266426
