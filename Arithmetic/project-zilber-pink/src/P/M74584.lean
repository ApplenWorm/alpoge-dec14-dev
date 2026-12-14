import P.M73891

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w523430
open w581521 Matrix MvPolynomial Filter Topology w632733.K
open W (v426578 w039537 v592540)
open w240050 (w608761)
variable {D : w063846} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {y : w295602 D.n ℝ}
  {u : w295602 D.n ℝ → σ → ℂ} {η : w295602 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : w295602 D.n ℝ → ℂ}
theorem w788416 (h : w964983.w488775 D j f) (t : ℂ) (e : ∀ y ∈ D.X, g y = t * f y ^ w) : w964983.w488775 D (w * j) g :=
  let ⟨C, c⟩ := h; ⟨‖t‖ ^ 2 * C ^ w, fun y m => by
    have : 0 ≤ w964983.v376252 D y := norm_nonneg _
    rw [e y m, norm_mul, norm_pow, mul_pow, pow_right_comm, mul_comm w, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (c y m) w) (by positivity)⟩
theorem w498881 (w744003 : w831318) (M0 : 0 < M) (w654583 : 3 ∣ M) (h : w890150 D M w η) {p : Fin r → Prop} (b : ∀ i, p i → w964983.w488775 D w (η · i))
    (n : ∀ y ∈ D.X, ∃ i, p i ∧ η y i ≠ 0) : w240050.w053045 M w η := by
  obtain ⟨T, e⟩ : ∃ T : Finset (Fin r), ∀ i, i ∈ T ↔ p i := by classical exact ⟨Finset.univ.filter p, Finset.mem_filter_univ⟩
  refine ⟨⟨_, w744003 D M w r η T M0 w654583 h (fun i x => b i ((e i).1 x)) fun y x => (n y x).imp fun i v => ⟨(e i).2 v.1, v.2⟩, fun S x => ?_⟩,
    h.2.1, w162713 h.2, h.1, fun j f => (h.2.2 j f).1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 x
  exact Finset.card_singleton i
theorem w689369 [Fintype κ] (w744003 : w831318) (M0 : 0 < M) (w654583 : 3 ∣ M) (W : v568754.w654877 D M η w) (w271445 : 0 < j) {Q : κ → MvPolynomial (Fin r) ℂ}
    (q : ∀ i, (Q i).IsHomogeneous j ∧ ∀ t, w964983.w488775 D (w * j) fun y => t * eval (η y) (Q i)) (n : ∀ y ∈ D.X, ∃ i, eval (η y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card κ + r ^ j, ∃ (e : Fin m → κ ⊕ (Fin j → Fin r)) (t : ℂ) (θ : w295602 D.n ℝ → Fin m → ℂ), t ≠ 0 ∧
      (w240050.w053045 M (w * j) θ ∧ ‖θ D.y₀‖ = 1) ∧ ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := by
  obtain ⟨m, l, e, t, t0, h⟩ := v956908 j (fun y : D.X => η y) Q ⟨_, mem_connectedComponentIn D.mem⟩ fun y => n y y.2
  obtain ⟨θ, hθ⟩ : ∃ θ : w295602 D.n ℝ → Fin m → ℂ, ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (fun y => θ y) fun y => hθ y
  have hm : ∀ a : κ ⊕ (Fin j → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous j := Sum.rec (fun i => (q i).1) w990506
  have w357546 : ∀ i, D.w387038 M (w * j) (θ · i) := fun i => w212795 (w793679 t (w029398 (w162713 W) (hm (e i)))) fun y _ => hθ y i
  refine ⟨m, l, e, t, θ, t0, ⟨w498881 w744003 M0 w654583 ⟨h1, mul_pos W.1 w271445, fun i f => ⟨fun a => ?_, fun ⟨P, a, b⟩ => w212795 (w029398 w357546 a) b⟩⟩
    (p := fun i => ∃ b, e i = .inl b) (fun i ⟨b, x⟩ => ?_) fun y x => h3 ⟨y, x⟩, h2⟩, hθ⟩
  · obtain ⟨P, p1, p2⟩ := (W.2 (j * i) f).1 (by rwa [← mul_assoc])
    obtain ⟨P', w042049, w182631⟩ := h4 i P p1
    exact ⟨P', w042049, fun y x => (p2 y x).trans (w182631 ⟨y, x⟩)⟩
  · rw [show (θ · i) = fun y => t * eval (η y) (Q b) from funext fun y => by rw [hθ, x]; rfl]
    exact (q b).2 t
end w399838.w561525.w523430
